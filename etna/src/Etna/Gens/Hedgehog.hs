module Etna.Gens.Hedgehog where

import           Data.List          (nub)
import           Data.List.NonEmpty (NonEmpty(..))
import           Hedgehog (Gen, MonadGen)
import qualified Hedgehog.Gen   as Gen
import qualified Hedgehog.Range as Range

import Etna.Properties

-- | Draw at most n distinct integers from [lo..hi] by oversampling and
-- dedupping. Avoids shuffling potentially-huge enumerations.
pickDistinctIntsHH :: MonadGen m => Int -> Int -> Int -> m [Int]
pickDistinctIntsHH n lo hi = do
  let oversample = max (n * 4) (n + 8)
  raw <- mapM (const (Gen.int (Range.linear lo hi))) [1 .. oversample]
  let uniq = take n (nub raw)
  if null uniq
    then pure [lo]
    else pure uniq

distinctKeyPairsHH :: MonadGen m => Int -> Int -> Int -> m (NonEmpty (Int, Char))
distinctKeyPairsHH maxN keyMin keyMax = do
  n <- Gen.int (Range.linear 1 maxN)
  ks <- pickDistinctIntsHH n keyMin keyMax
  vs <- mapM (const (Gen.element ['a' .. 'z'])) ks
  case zip ks vs of
    []     -> error "distinctKeyPairsHH: empty"
    (x:rs) -> pure (x :| rs)

distinctIntsHH :: MonadGen m => Int -> Int -> Int -> m (NonEmpty Int)
distinctIntsHH maxN lo hi = do
  n <- Gen.int (Range.linear 1 maxN)
  ks <- pickDistinctIntsHH n lo hi
  case ks of
    []     -> error "distinctIntsHH: empty"
    (x:xs) -> pure (x :| xs)

------------------------------------------------------------------------------
-- Upstream-matching ranges:
--   keys: -1000..1000 (upstream uses Range.linear (-100) 100)
--   sizes: 1..50      (upstream uses exponential 1..8; we go wider)
------------------------------------------------------------------------------

gen_delete_max_ne_map_keys_shrink :: Gen NeMapPairs
gen_delete_max_ne_map_keys_shrink = NeMapPairs <$> distinctKeyPairsHH 50 (-1000) 1000

gen_delete_max_ne_int_map_keys_shrink :: Gen NeIntMapPairs
gen_delete_max_ne_int_map_keys_shrink = NeIntMapPairs <$> distinctKeyPairsHH 50 (-1000) 1000

gen_delete_max_ne_set_shrink :: Gen NeSetElems
gen_delete_max_ne_set_shrink = NeSetElems <$> distinctIntsHH 50 (-1000) 1000

gen_delete_max_ne_int_set_shrink :: Gen NeIntSetElems
gen_delete_max_ne_int_set_shrink = NeIntSetElems <$> distinctIntsHH 50 (-1000) 1000

gen_intersperse_length_invariant :: Gen NeSeqElems
gen_intersperse_length_invariant = do
  -- Cover singletons but without the previous heavy 2:1 bias toward 1.
  n <- Gen.int (Range.linear 1 50)
  xs <- mapM (const (Gen.int (Range.linear (-1000) 1000))) [1 .. n]
  sep <- Gen.int (Range.linear (-1000) 1000)
  case xs of
    []     -> error "gen_intersperse: impossible"
    (x:rs) -> pure (NeSeqElems (x :| rs) sep)

gen_split_left_partition_at_upper_bound :: Gen SplitArgs
gen_split_left_partition_at_upper_bound = do
  n <- Gen.int (Range.linear 2 50)
  ks <- pickDistinctIntsHH n (-1000) 1000
  vs <- mapM (const (Gen.element ['a' .. 'z'])) ks
  case zip ks vs of
    []     -> error "gen_split: empty"
    (x:rs) -> pure (SplitArgs (x :| rs))

gen_is_submap_of_reflexive_and_key_exists :: Gen SubmapArgs
gen_is_submap_of_reflexive_and_key_exists = do
  a <- distinctKeyPairsHH 50 (-1000) 1000
  b <- distinctKeyPairsHH 50 (-1000) 1000
  pure (SubmapArgs a b)

gen_update_lookup_returns_original :: Gen UpdLookupArgs
gen_update_lookup_returns_original = do
  pairs <- distinctKeyPairsHH 50 (-1000) 1000
  mode <- Gen.element [0, 1]
  pure (UpdLookupArgs pairs mode)
