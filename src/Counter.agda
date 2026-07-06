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
open import Bitvectors renaming (len to blength)
import Tree as T
open import Tree using (Tree ; Node ; Leaf ; Path ; Here ; Left ; Right)
open import Pow2
open import Data.Product
open import Data.Sum

open Relation.Binary.PropositionalEquality.≡-Reasoning

-- A binary counter. This datatype is similar to Bin, but describes
-- two digits recursive step. These digits can be combined to construct
-- two binary numbers `P` and `N`. The actual value of the counter is
-- defined as `P - N`.
data BC : Set where
  end : BC
  zero-zero : BC → BC
  zero-one : BC → BC
  one-zero : BC → BC

-- Compute the length of a counter, which is the same as the length of
-- each of the binary numbers `P` and `N` described by it.
len-BC : BC → ℕ
len-BC end = 0
len-BC (zero-zero bc) = suc (len-BC bc)
len-BC (zero-one bc) = suc (len-BC bc)
len-BC (one-zero bc) = suc (len-BC bc)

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
-- CONVERSION
-- 
-- 
-- Convert a binary counter to a Bin or ℕ or the other way around.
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
LEMMA-increment-correct : (b : Bin) → increment (Bin-to-BC b) ≡ Bin-to-BC (bsucc b)
LEMMA-increment-correct End = refl
LEMMA-increment-correct (One b) = cong zero-zero (LEMMA-increment-correct b)
LEMMA-increment-correct (Zero b) = cong one-zero refl






-- 
-- The following section is constructed as follows:
-- * We start by defining a function graph for incrementing (A) a BC and a function graph for decrementing a BC (C).
-- * We then prove an amortized-complexity bound for incrementing (B) (this is omitted for decrementing, because of the next step)
-- * Next, we construct a function graph for increment and decrement combined (named BC-operation)
-- * Finally, we use this graph to prove constant amortized complexity on a sequence of increment/ decrement operations.
-- 


-- 
-- (A) Function graph for incrementing a binary counter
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
-- 
-- 
-- 
-- 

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

-- count-ones : BC → ℕ
-- count-ones end = 0
-- count-ones (zero-zero bc) = count-ones bc
-- count-ones (zero-one bc) = suc (count-ones bc)
-- count-ones (one-zero bc) = suc (count-ones bc)

-- credit-BC-Increment≡count-ones : (bc : BC) → credit-BC-Increment bc ≡ count-ones bc
-- credit-BC-Increment≡count-ones end = refl
-- credit-BC-Increment≡count-ones (zero-zero bc) = credit-BC-Increment≡count-ones bc
-- credit-BC-Increment≡count-ones (zero-one bc) = cong suc (credit-BC-Increment≡count-ones bc)
-- credit-BC-Increment≡count-ones (one-zero bc) = cong suc (credit-BC-Increment≡count-ones bc)

amortized-cost-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
amortized-cost-BC-Increment {bc} {bc'} bcInc = cost-BC-Increment bcInc + credit-BC-Increment bc' ∸ credit-BC-Increment bc

-- 
-- (B) Incrementing has a constant amortized complexity. Note that the (amortized) cost
-- is 2, except in the case where we can decrement `N` (i.e. the `zero-one` case).
amortized-cost-BC-Increment-bound : {bc bc' : BC} → (inc : BC-Increment bc bc') → amortized-cost-BC-Increment inc ≤ 2
amortized-cost-BC-Increment-bound {end} {one-zero end} inc-end = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-bound {zero-zero bc} {one-zero bc} inc-zero-zero rewrite +-∸-assoc 2 {credit-BC-Increment bc} {credit-BC-Increment bc} (n≤n (credit-BC-Increment bc)) rewrite n∸n≡0 (credit-BC-Increment bc) = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-bound {zero-one bc} {zero-zero bc} inc-zero-one rewrite n∸n≡0 (credit-BC-Increment bc) = z≤n
amortized-cost-BC-Increment-bound {one-zero bc} {zero-zero bc'} (inc-one-zero inc) = amortized-cost-BC-Increment-bound inc

-- KEEP?
potential-amortized-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
potential-amortized-BC-Increment inc-end = 2
potential-amortized-BC-Increment inc-zero-zero = 2
potential-amortized-BC-Increment inc-zero-one = 0
potential-amortized-BC-Increment (inc-one-zero bcInc) = potential-amortized-BC-Increment bcInc

-- KEEP?
potential-amortized-BC-Increment-constant : {bc bc' : BC} → (bcInc : BC-Increment bc bc') → potential-amortized-BC-Increment bcInc ≤ 2
potential-amortized-BC-Increment-constant inc-end = s≤s (s≤s z≤n)
potential-amortized-BC-Increment-constant inc-zero-zero = s≤s (s≤s z≤n)
potential-amortized-BC-Increment-constant inc-zero-one = z≤n
potential-amortized-BC-Increment-constant (inc-one-zero bcInc) = potential-amortized-BC-Increment-constant bcInc

-- Verify that the amortized cost is never negative (since we use ∸ instead of -)
amortized-cost-BC-Increment-sane : {bc bc' : BC} → (inc : BC-Increment bc bc') → credit-BC-Increment bc ≤ cost-BC-Increment inc + credit-BC-Increment bc'
amortized-cost-BC-Increment-sane {end} {one-zero bc'} inc-end = z≤n
amortized-cost-BC-Increment-sane {zero-zero bc} {one-zero bc} inc-zero-zero = n≤m+n 2 (credit-BC-Increment (zero-zero bc))
amortized-cost-BC-Increment-sane {zero-one bc} {zero-zero bc} inc-zero-one = n≤n (credit-BC-Increment (zero-one bc))
amortized-cost-BC-Increment-sane {one-zero bc} {zero-zero bc'} (inc-one-zero inc) = s≤s (amortized-cost-BC-Increment-sane inc)

-- 
-- 
-- 
-- 
-- 
-- 
-- 
-- 
-- 

-- 
-- (C) Function graph for decrementing a binary counter.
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
-- (D) A function graph for an operation that could be either incrementing or decrementing a BC
-- 
data BC-Op : BC → BC → Set where
  bc-decr : {bc bc' : BC} → BC-Decrement bc bc' → BC-Op bc bc'
  bc-incr : {bc bc' : BC} → BC-Increment bc bc' → BC-Op bc bc'

-- 
-- Following the lecture notes, we use the potential method, as this gives
-- a tighter bound than the taxation method.
potential-BC-Op : (bc : BC) → ℕ
potential-BC-Op end = 0
potential-BC-Op (zero-zero bc) = potential-BC-Op bc
potential-BC-Op (zero-one bc) = suc (potential-BC-Op bc)
potential-BC-Op (one-zero bc) = suc (potential-BC-Op bc)

-- KEEP?
correct-potential-BC-Op : (bc : BC) → potential-BC-Op end ≤ potential-BC-Op bc
correct-potential-BC-Op end = z≤n
correct-potential-BC-Op (zero-zero bc) = correct-potential-BC-Op bc
correct-potential-BC-Op (zero-one bc) = z≤n
correct-potential-BC-Op (one-zero bc) = z≤n

-- 
-- The cost for a BC-Op is defined exactly as it would be for BC-Increment/ BC-Decrement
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
-- The proof of constant (amortized) complexity on any sequence of increment/ decrement
-- operations on a binary counter.
constant-amortized-cost-BC-Op : {bc bc' : BC} → (bcOp : BC-Op bc bc') → amortized-cost-BC-Op bcOp ≤ 2
constant-amortized-cost-BC-Op {end} {end} (bc-decr decr-end) = z≤n
constant-amortized-cost-BC-Op {zero-zero bc} {zero-one bc} (bc-decr decr-zero-zero) rewrite +-∸-assoc 2 {potential-BC-Op bc} {potential-BC-Op bc} (n≤n (potential-BC-Op bc)) = s≤s (s≤s (subst (_≤ 0) (sym (n∸n≡0 (potential-BC-Op bc))) z≤n ))
constant-amortized-cost-BC-Op {zero-one bc} {zero-zero bc'} (bc-decr (decr-zero-one x)) = constant-amortized-cost-BC-Op {bc} {bc'} (bc-decr x)
constant-amortized-cost-BC-Op {one-zero bc} {zero-zero bc} (bc-decr decr-one-zero) rewrite n∸n≡0 (potential-BC-Op bc) = z≤n
constant-amortized-cost-BC-Op {end} {one-zero bc} (bc-incr inc-end) = s≤s (s≤s z≤n)
constant-amortized-cost-BC-Op {zero-zero bc} {one-zero bc} (bc-incr inc-zero-zero) rewrite +-∸-assoc 2 {potential-BC-Op bc} {potential-BC-Op bc} (n≤n (potential-BC-Op bc)) = s≤s (s≤s (subst (_≤ 0) (sym (n∸n≡0 (potential-BC-Op bc))) z≤n))
constant-amortized-cost-BC-Op {zero-one bc} {zero-zero bc} (bc-incr inc-zero-one) rewrite n∸n≡0 (potential-BC-Op bc) = z≤n
constant-amortized-cost-BC-Op {one-zero bc} {zero-zero bc'} (bc-incr (inc-one-zero x)) = constant-amortized-cost-BC-Op (bc-incr x)

