open import Data.Nat
open import Data.Maybe
open import Data.Nat.DivMod
open import Data.Unit using (⊤)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; trans ; sym; subst)
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Agda.Builtin.Nat using (mod-helper ; div-helper)
open import Bin
open import Data.Product
open import Data.Sum

open import Helpers

open Relation.Binary.PropositionalEquality.≡-Reasoning



-- 
-- Amortized complexity of incrementing/ decrementing a binary counter.
-- 
-- We show that the amortized complexity of a sequence of increments
-- and decrements on a binary counter is bound by a constant. We do this
-- by defining separate function graphs for increment/ decrement and an
-- overarching graph `BC-Op` that can be either an increment or decrement.
-- * We first separately prove constant-bounded complexity of increment
--   (though this is implied by the later combined proof).
-- * For the proof on incr/decr combined we use the potential method,
--   which gives a tighter bound than the taxation method.
-- 
-- 


-- A binary counter. This datatype is similar to Bin, but describes
-- two digits recursive step. These digits can be combined to construct
-- two binary numbers `P` and `N`. The actual value of the counter is
-- defined as `P - N`.
data BC : Set where
  end : BC
  zero-zero : BC → BC
  zero-one : BC → BC
  one-zero : BC → BC


-- Extract the two binary numbers `P` and `N` from a counter.
getBins : BC → Bin × Bin
getBins end = End , End
getBins (zero-zero bc') with getBins bc'
... | b , b' = Zero b , Zero b'
getBins (zero-one bc') with getBins bc'
... | b , b' = Zero b , One b'
getBins (one-zero bc') with getBins bc'
... | b , b' = One b , Zero b'


-- 
-- Convert a binary counter to a Bin or ℕ or the other way around.
-- 
-- We only use the Definition of `Bin-to-BC` to show that increment corresponds
-- to bsucc. Note that these definitions restrict use to non-negative nubers,
-- which is not necesary for the proofs.
-- 

BC-to-Bin : BC → Bin
BC-to-Bin bc with getBins bc
... | b , b' = sub b b'

BC-to-ℕ : BC → ℕ
BC-to-ℕ bc = fromBin (BC-to-Bin bc)

Bin-to-BC : Bin → BC
Bin-to-BC End = end
Bin-to-BC (One b) = one-zero (Bin-to-BC b)
Bin-to-BC (Zero b) = zero-zero (Bin-to-BC b)

ℕ-to-BC : ℕ → BC
ℕ-to-BC n = Bin-to-BC (toBin n)

--
-- INCREMENT/ DECREMENT
-- 
-- 
-- This follows the method described in the amortized analysis lecture
-- 

increment : BC → BC
increment end = one-zero end
increment (zero-zero bc) = one-zero bc
increment (zero-one bc) = zero-zero bc
increment (one-zero bc) = zero-zero (increment bc)

decrement : BC → BC
decrement end = end
decrement (zero-zero bc) = zero-one bc
decrement (zero-one bc) = zero-zero (decrement bc)
decrement (one-zero bc) = zero-zero bc

-- 
-- Sanity check on the correctness of increment.
-- 
-- Since these definitions were taken from existing literature,
-- this is probably unnecesary.
-- 
increment-correct : (b : Bin) → increment (Bin-to-BC b) ≡ Bin-to-BC (bsucc b)
increment-correct End = refl
increment-correct (One b) = cong zero-zero (increment-correct b)
increment-correct (Zero b) = cong one-zero refl



-- 
-- Function graph for incrementing a binary counter
-- 
data BC-Increment : BC → BC → Set where
  inc-end : BC-Increment end (one-zero end)
  inc-zero-zero : {bc : BC} → BC-Increment (zero-zero bc) (one-zero bc)
  inc-zero-one : {bc : BC} → BC-Increment (zero-one bc) (zero-zero bc)
  inc-one-zero : {bc bc' : BC} → BC-Increment bc bc' → BC-Increment (one-zero bc) (zero-zero bc')


correct-BC-Increment : (bc bc' : BC) → (bcInc : BC-Increment bc bc') → increment bc ≡ bc'
correct-BC-Increment end (one-zero bc') inc-end = refl
correct-BC-Increment (zero-zero bc) (one-zero bc') inc-zero-zero = refl
correct-BC-Increment (zero-one bc) (zero-zero bc') inc-zero-one = refl
correct-BC-Increment (one-zero bc) (zero-zero bc') (inc-one-zero bcInc) = cong zero-zero (correct-BC-Increment bc bc' bcInc)


-- 
-- The cost of incrementing a binary counter is equivalent to the cost of
-- incrementing the first of the two binary numbers it described (`P`).
-- Note, however, that the actual action taken differs, specifically
-- in the case of `zero-one`, where de decrement `N` instead of incrementing
-- `P`.
cost-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
cost-BC-Increment inc-end = 1
cost-BC-Increment inc-zero-zero = 1
cost-BC-Increment inc-zero-one = 1
cost-BC-Increment (inc-one-zero x) = suc (cost-BC-Increment x)

-- 
-- The credit of a binary counter in the context of incrementing is defined
-- as the total number of ones in both `P` and `N`. This makes sense, because
-- the cost of incrementing is essentially equal to the number of leading
-- ones.
credit-BC-Increment : BC → ℕ
credit-BC-Increment end = 0
credit-BC-Increment (zero-zero bc) = credit-BC-Increment bc
credit-BC-Increment (zero-one bc) = suc (credit-BC-Increment bc)
credit-BC-Increment (one-zero bc) = suc (credit-BC-Increment bc)

amortized-cost-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
amortized-cost-BC-Increment {bc} {bc'} bcInc = cost-BC-Increment bcInc + credit-BC-Increment bc' ∸ credit-BC-Increment bc

-- 
-- Incrementing has a constant amortized complexity. Note that the (amortized) cost
-- is 2, except in the case where we can decrement `N` (i.e. the `zero-one` case).
amortized-cost-BC-Increment-bound : {bc bc' : BC} → (inc : BC-Increment bc bc') → amortized-cost-BC-Increment inc ≤ 2
amortized-cost-BC-Increment-bound {end} {one-zero end} inc-end = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-bound {zero-zero bc} {one-zero bc} inc-zero-zero rewrite +-∸-assoc 2 {credit-BC-Increment bc} {credit-BC-Increment bc} (n≤n (credit-BC-Increment bc)) rewrite n∸n≡0 (credit-BC-Increment bc) = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-bound {zero-one bc} {zero-zero bc} inc-zero-one rewrite n∸n≡0 (credit-BC-Increment bc) = z≤n
amortized-cost-BC-Increment-bound {one-zero bc} {zero-zero bc'} (inc-one-zero inc) = amortized-cost-BC-Increment-bound inc


-- 
-- Function graph for decrementing a binary counter.
-- 
data BC-Decrement : BC → BC → Set where
  decr-end : BC-Decrement end end
  decr-zero-zero : {bc : BC} → BC-Decrement (zero-zero bc) (zero-one bc)
  decr-zero-one : {bc bc' : BC} → BC-Decrement bc bc' → BC-Decrement (zero-one bc) (zero-zero bc')
  decr-one-zero : {bc : BC} → BC-Decrement (one-zero bc) (zero-zero bc)

correct-BC-Decrement : {bc bc' : BC} → (bcDecr : BC-Decrement bc bc') → decrement bc ≡ bc'
correct-BC-Decrement decr-end = refl
correct-BC-Decrement decr-zero-zero = refl
correct-BC-Decrement (decr-zero-one bcDecr) = cong zero-zero (correct-BC-Decrement bcDecr)
correct-BC-Decrement decr-one-zero = refl


-- 
-- We don't provide extra cost/ credit-functions for decrement,
-- as this is already covered in the next section.
-- 



-- 
-- A function graph for an operation that could be either incrementing or decrementing a BC
-- 
data BC-Op : BC → BC → Set where
  bc-decr : {bc bc' : BC} → BC-Decrement bc bc' → BC-Op bc bc'
  bc-incr : {bc bc' : BC} → BC-Increment bc bc' → BC-Op bc bc'

-- 
-- Following the lecture notes, we use the potential method, as this gives
-- a tighter bound than the taxation method. We define the potential to be
-- the total number of ones in `P` and `N` combined.
-- 
potential-BC-Op : (bc : BC) → ℕ
potential-BC-Op end = 0
potential-BC-Op (zero-zero bc) = potential-BC-Op bc
potential-BC-Op (zero-one bc) = suc (potential-BC-Op bc)
potential-BC-Op (one-zero bc) = suc (potential-BC-Op bc)

-- 
-- The cost for a BC-Op is defined exactly as it would be for BC-Increment/ BC-Decrement
-- 
-- 
cost-BC-Op : {bc bc' : BC} → BC-Op bc bc' → ℕ
cost-BC-Op (bc-decr decr-end) = 0
cost-BC-Op (bc-incr inc-end) = 1
cost-BC-Op (bc-decr decr-zero-zero) = 1
cost-BC-Op (bc-incr inc-zero-zero) = 1
cost-BC-Op (bc-decr (decr-zero-one x)) = suc (cost-BC-Op (bc-decr x))
cost-BC-Op (bc-incr inc-zero-one) = 1
cost-BC-Op (bc-decr decr-one-zero) = 1
cost-BC-Op (bc-incr (inc-one-zero x)) = suc (cost-BC-Op (bc-incr x))

amortized-cost-BC-Op : {bc bc' : BC} → BC-Op bc bc' → ℕ
amortized-cost-BC-Op {bc} {bc'} bcOp = cost-BC-Op bcOp + potential-BC-Op bc' ∸ potential-BC-Op bc

-- 
-- THEOREM: Amortized complexity of any sequence of increment/ decrement
--          operations on a binary counter is bounded by a constant (2).
-- 
amortized-cost-BC-Op-bound : {bc bc' : BC} → (bcOp : BC-Op bc bc') → amortized-cost-BC-Op bcOp ≤ 2
amortized-cost-BC-Op-bound {end} {end} (bc-decr decr-end) = z≤n
amortized-cost-BC-Op-bound {zero-zero bc} {zero-one bc} (bc-decr decr-zero-zero) rewrite +-∸-assoc 2 {potential-BC-Op bc} {potential-BC-Op bc} (n≤n (potential-BC-Op bc)) = s≤s (s≤s (subst (_≤ 0) (sym (n∸n≡0 (potential-BC-Op bc))) z≤n ))
amortized-cost-BC-Op-bound {zero-one bc} {zero-zero bc'} (bc-decr (decr-zero-one x)) = amortized-cost-BC-Op-bound {bc} {bc'} (bc-decr x)
amortized-cost-BC-Op-bound {one-zero bc} {zero-zero bc} (bc-decr decr-one-zero) rewrite n∸n≡0 (potential-BC-Op bc) = z≤n
amortized-cost-BC-Op-bound {end} {one-zero bc} (bc-incr inc-end) = s≤s (s≤s z≤n)
amortized-cost-BC-Op-bound {zero-zero bc} {one-zero bc} (bc-incr inc-zero-zero) rewrite +-∸-assoc 2 {potential-BC-Op bc} {potential-BC-Op bc} (n≤n (potential-BC-Op bc)) = s≤s (s≤s (subst (_≤ 0) (sym (n∸n≡0 (potential-BC-Op bc))) z≤n))
amortized-cost-BC-Op-bound {zero-one bc} {zero-zero bc} (bc-incr inc-zero-one) rewrite n∸n≡0 (potential-BC-Op bc) = z≤n
amortized-cost-BC-Op-bound {one-zero bc} {zero-zero bc'} (bc-incr (inc-one-zero x)) = amortized-cost-BC-Op-bound (bc-incr x)
