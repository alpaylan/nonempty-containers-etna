module Etna.Gens.QuickCheck where

import           Data.List          (nub)
import           Data.List.NonEmpty (NonEmpty(..))
import qualified Test.QuickCheck as QC

import Etna.Properties

-- Helper: produce a non-empty list of size 1..maxN with distinct keys
-- drawn uniformly from [keyMin .. keyMax]. We oversample and dedupe to
-- avoid shuffling a potentially huge enumeration each draw.
distinctKeyPairsSimple :: Int -> Int -> Int -> QC.Gen (NonEmpty (Int, Char))
distinctKeyPairsSimple maxN keyMin keyMax = do
  n <- QC.choose (1, maxN)
  ks <- pickDistinctInts n keyMin keyMax
  vs <- QC.vectorOf (length ks) (QC.elements ['a' .. 'z'])
  case zip ks vs of
    []       -> error "distinctKeyPairsSimple: empty"
    (x:rest) -> pure (x :| rest)

distinctInts :: Int -> Int -> Int -> QC.Gen (NonEmpty Int)
distinctInts maxN lo hi = do
  n <- QC.choose (1, maxN)
  ks <- pickDistinctInts n lo hi
  case ks of
    []     -> error "distinctInts: empty"
    (x:xs) -> pure (x :| xs)

-- | Draw at most n distinct integers from [lo..hi], oversampling and
-- dedupping. Always returns at least one int (lo) when the range is
-- non-empty.
pickDistinctInts :: Int -> Int -> Int -> QC.Gen [Int]
pickDistinctInts n lo hi = do
  let oversample = max (n * 4) (n + 8)
  raw <- QC.vectorOf oversample (QC.choose (lo, hi))
  let uniq = take n (nub raw)
  if null uniq
    then pure [lo]
    else pure uniq

------------------------------------------------------------------------------
-- Upstream-matching ranges:
--   keys: -1000..1000 (upstream Hedgehog uses (-100)..100 linear)
--   sizes: 1..50      (upstream uses exponential 1..8; we go wider)
------------------------------------------------------------------------------

gen_delete_max_ne_map_keys_shrink :: QC.Gen NeMapPairs
gen_delete_max_ne_map_keys_shrink = NeMapPairs <$> distinctKeyPairsSimple 50 (-1000) 1000

gen_delete_max_ne_int_map_keys_shrink :: QC.Gen NeIntMapPairs
gen_delete_max_ne_int_map_keys_shrink = NeIntMapPairs <$> distinctKeyPairsSimple 50 (-1000) 1000

gen_delete_max_ne_set_shrink :: QC.Gen NeSetElems
gen_delete_max_ne_set_shrink = NeSetElems <$> distinctInts 50 (-1000) 1000

gen_delete_max_ne_int_set_shrink :: QC.Gen NeIntSetElems
gen_delete_max_ne_int_set_shrink = NeIntSetElems <$> distinctInts 50 (-1000) 1000

gen_intersperse_length_invariant :: QC.Gen NeSeqElems
gen_intersperse_length_invariant = do
  -- Cover singletons too, but without the previous heavy 2:1 bias toward 1.
  n <- QC.choose (1, 50)
  xs <- QC.vectorOf n (QC.choose (-1000, 1000))
  sep <- QC.choose (-1000, 1000)
  case xs of
    []     -> error "gen_intersperse: impossible"
    (x:rs) -> pure (NeSeqElems (x :| rs) sep)

gen_split_left_partition_at_upper_bound :: QC.Gen SplitArgs
gen_split_left_partition_at_upper_bound = do
  -- Need >= 2 distinct keys to exercise the bug; the property Discards
  -- length-1 cases anyway.
  n <- QC.choose (2, 50)
  ks <- pickDistinctInts n (-1000) 1000
  vs <- QC.vectorOf (length ks) (QC.elements ['a' .. 'z'])
  case zip ks vs of
    []     -> error "gen_split: empty"
    (x:rs) -> pure (SplitArgs (x :| rs))

gen_is_submap_of_reflexive_and_key_exists :: QC.Gen SubmapArgs
gen_is_submap_of_reflexive_and_key_exists = do
  a <- distinctKeyPairsSimple 50 (-1000) 1000
  b <- distinctKeyPairsSimple 50 (-1000) 1000
  pure (SubmapArgs a b)

gen_update_lookup_returns_original :: QC.Gen UpdLookupArgs
gen_update_lookup_returns_original = do
  pairs <- distinctKeyPairsSimple 50 (-1000) 1000
  mode <- QC.elements [0, 1]
  pure (UpdLookupArgs pairs mode)
