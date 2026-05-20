{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE MultiParamTypeClasses #-}

module Etna.Gens.SmallCheck where

import           Data.List.NonEmpty (NonEmpty(..))
import qualified Test.SmallCheck.Series as SC

import Etna.Properties

-- SmallCheck is a bounded-enumeration backend. Unlike random PBTs,
-- enumeration depth is typically small (<= 6), so ranges are governed by
-- the depth parameter d. We widen the explicit caps to better match
-- upstream Hedgehog's (-100)..100 / 1..8 distribution while still
-- enumerating compactly.

charSpace :: Monad m => SC.Series m Char
charSpace = SC.generate (\_ -> ['a' .. 'd'])

-- | Enumerate integers around 0 with both signs at depth d.
--   At depth d, yields [-d, -d+1, ..., -1, 0, 1, ..., d] capped at hi.
signedSpace :: Monad m => Int -> SC.Series m Int
signedSpace hi = SC.generate (\d -> let k = min (d + 1) hi in [-k .. k])

intSpaceSmall :: Monad m => SC.Series m Int
intSpaceSmall = signedSpace 50

intSpaceMid :: Monad m => SC.Series m Int
intSpaceMid = signedSpace 50

-- | Build a non-empty list of distinct keys. We pull from a small-enough
-- prefix of the (signed) integer enumeration to keep enumeration finite,
-- but allow larger maxN / wider keyMax than the previous (4, 5).
distinctKeyPairsSC :: Monad m => Int -> Int -> SC.Series m (NonEmpty (Int, Char))
distinctKeyPairsSC maxN keyMax = do
  n <- SC.generate (\d -> [1 .. min (d + 1) maxN])
  let keys = take n (signedKeys keyMax)
  vs <- mapM (const charSpace) keys
  case zip keys vs of
    []     -> error "distinctKeyPairsSC: empty"
    (x:xs) -> pure (x :| xs)

distinctIntsSC :: Monad m => Int -> Int -> SC.Series m (NonEmpty Int)
distinctIntsSC maxN keyMax = do
  n <- SC.generate (\d -> [1 .. min (d + 1) maxN])
  case take n (signedKeys keyMax) of
    []     -> error "distinctIntsSC: empty"
    (x:xs) -> pure (x :| xs)

-- | Distinct integer keys ordered to surface negative values quickly.
-- E.g. signedKeys 50 = [0, 1, -1, 2, -2, 3, -3, ...] up to absolute value 50.
signedKeys :: Int -> [Int]
signedKeys hi = 0 : concatMap (\k -> [k, -k]) [1 .. hi]

------------------------------------------------------------------------------
-- Widened ranges:
--   keys: signed enumeration, magnitude up to 50 (vs prior 0..5)
--   sizes: 1..50                                (vs prior 1..4 / 1..3)
------------------------------------------------------------------------------

series_delete_max_ne_map_keys_shrink :: Monad m => SC.Series m NeMapPairs
series_delete_max_ne_map_keys_shrink = NeMapPairs <$> distinctKeyPairsSC 50 50

series_delete_max_ne_int_map_keys_shrink :: Monad m => SC.Series m NeIntMapPairs
series_delete_max_ne_int_map_keys_shrink = NeIntMapPairs <$> distinctKeyPairsSC 50 50

series_delete_max_ne_set_shrink :: Monad m => SC.Series m NeSetElems
series_delete_max_ne_set_shrink = NeSetElems <$> distinctIntsSC 50 50

series_delete_max_ne_int_set_shrink :: Monad m => SC.Series m NeIntSetElems
series_delete_max_ne_int_set_shrink = NeIntSetElems <$> distinctIntsSC 50 50

series_intersperse_length_invariant :: Monad m => SC.Series m NeSeqElems
series_intersperse_length_invariant = do
  n <- SC.generate (\d -> [1 .. min (d + 1) 50])
  xs <- mapM (const intSpaceSmall) [1 .. n]
  sep <- intSpaceSmall
  case xs of
    []     -> error "series_intersperse: impossible"
    (x:rs) -> pure (NeSeqElems (x :| rs) sep)

series_split_left_partition_at_upper_bound :: Monad m => SC.Series m SplitArgs
series_split_left_partition_at_upper_bound = do
  -- Need >= 2 distinct keys.
  n <- SC.generate (\d -> [2 .. max 2 (min (d + 2) 50)])
  let keys = take n (signedKeys 50)
  vs <- mapM (const charSpace) keys
  case zip keys vs of
    []     -> error "series_split: empty"
    (x:xs) -> pure (SplitArgs (x :| xs))

series_is_submap_of_reflexive_and_key_exists :: Monad m => SC.Series m SubmapArgs
series_is_submap_of_reflexive_and_key_exists = do
  a <- distinctKeyPairsSC 50 50
  b <- distinctKeyPairsSC 50 50
  pure (SubmapArgs a b)

series_update_lookup_returns_original :: Monad m => SC.Series m UpdLookupArgs
series_update_lookup_returns_original = do
  pairs <- distinctKeyPairsSC 50 50
  mode <- SC.generate (\_ -> [0, 1])
  pure (UpdLookupArgs pairs mode)
