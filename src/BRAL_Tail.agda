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
open import Data.Product
open import Data.Sum

open import Bin
open import Helpers
open import BRALs



-- 
-- Amortized complexity of the tail-operation on RALs
-- 
-- In `BRAL_Cons.agda` we quite easily showed a relation between
-- the complexity of bsucc and cons. A similar relation exists
-- between bdecr and tail, but this is a lot harder to prove.
-- 
-- In the case of bdecr, we keep flipping (leading) zeros to
-- ones. The first one we encounter is flipped to zero, which
-- finalizes the operation. In the case of tail, we also have
-- a situation where all leading empty slots (zeros) are filled
-- (become ones), but we need to first retrieve the data to
-- fill them with. This data comes from the first tree we encounter.
-- 
-- 
-- Example:
-- 
--                    /       \
--                   /         \
--        / \       / \       / \     becomes             / \
--       /   \     /   \     /   \                       /   \
--  ()  ()   ()  (x1) (x2) (x3) (x4)            (x2)   (x3) (x4)
-- 
-- 
-- We essentially keep splitting the first tree, and spread it out
-- over all preceding slots. The only exception is the case where
-- the first slot is occupied, in which case we simply empty that.
-- When considering the cost, however, we see that the number of
-- splits is equal to the number of leading zeros. We can therefore
-- say that the cost of the tail operation is still linear in the
-- number of leading zeros.
-- 
-- Two other notes:
-- 1.
-- In the example above, we are technically left with an empty
-- third tree. This is similar to bdecr, where we might end with
-- a trailing zero. This complicates proving properties in the
-- context of tail. We therefore introduce a `simpl-ral` function
-- that removes such trailing zeros.
-- 
-- 2.
-- We need a join function to combine the newly created trees in
-- the tail operation: `joinT`. While this function seems trivial, it can
-- cause some problems on the type-level.
-- 



--
-- Simplify a RAL
-- 
-- The RAL-equivalent of simpl. Removes any trailing zeros (empty tree-slots)
-- This is useful in the context of tail-operations.
-- 
simpl-ral : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → RAL A n (simpl b)
simpl-ral {n} {A} {End} Nil = Nil
simpl-ral {n} {A} {One b} (Cons₁ x ral) = Cons₁ x (simpl-ral ral)
simpl-ral {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral {suc n} {A} {b} ral
... | End | Nil = Nil
... | Zero b' | Cons₀ ral' = Cons₀ (Cons₀ ral')
... | One b' | Cons₁ x ral' = Cons₀ (Cons₁ x ral')

-- 
-- Concatenate two RALs.
-- 
-- A direct concatenation is only possible if the index of the first tree of
-- the second RAL is one greater than the index of the final tree of the first RAL.
-- The only alternative to this would be to insert elements from one tree into the
-- other one by one.
-- 
-- = 0 = 1 = 2 = 3 ... 4  = 5  =    <- indices of trees
-- = 1 = 2 = 4 = 8 ... 16 = 32 =    <- sizes of trees
-- 
joinT : {n : ℕ} {b b' : Bin} {A : Set} →
  RAL A n b → RAL A (n + binLength b) b' → RAL A n (b ++ b')
joinT {n} {b} {b'} {A} Nil ral' = subst (λ z → RAL A z b') (n+0≡n n) ral'
joinT {n} {One b} {b'} {A} (Cons₁ t ral) ral' =
  Cons₁ t (joinT {suc n} {b} {b'} {A} ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral'))
joinT {n} {Zero b} {b'} {A} (Cons₀ ral) ral' = Cons₀ (joinT ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral'))


-- 
-- Function to compute the tail of a Tree
-- 
-- Since the tail of any tree with more than 2 elements cannot be another tree,
-- the output must be a RAL. Recall that a tree of type `Tree A n` has `2^ n`
-- elements. The resulting RAL must therefore have `2^ n - 1` elements, which
-- is reflected in the corresponding binary number.
-- 
tailT : {n : ℕ} {A : Set} → Tree A n → RAL A 0 (toBin (pred (2^ n)))
tailT {zero} {A} _ = Nil
tailT {suc n} {A} (Node l r) rewrite toBin-pred-pow2≡ones (suc n) = subst (RAL A 0) tailT-helper (joinT (tailT l) (Cons₁ (subst (Tree A) (sym (length-toBin-2^ n)) r) Nil))
  where
    join-ones : (m : ℕ) → One (ones m) ≡ ones m ++ One End
    join-ones zero = refl
    join-ones (suc m) = cong One (join-ones m)

    tailT-helper : toBin (pred (2^ n)) ++ One End ≡ One (ones n)
    tailT-helper rewrite toBin-pred-pow2≡ones n = sym (join-ones n)

    length-toBin-2^ : (m : ℕ) → binLength (toBin (pred (2^ m))) ≡ m
    length-toBin-2^ m with 2^n≡suc-m {m}
    ... | m' , P = subst (λ z → binLength z ≡ m) (sym (toBin-pred-pow2≡ones m)) (len-ones {m})

-- 
-- Compute the tail of a RAL
-- 
-- We start with a helper function that works on RALs starting at any index.
-- In practice, this helper function is use more than the actual function
-- (which only works on RALs starting at index 0), since we mostly use it
-- in recursive proofs.
-- 
rTail' : {n : ℕ} {A : Set} {b : Bin} ⦃ nz : NonZeroB b ⦄ → RAL A n b → RAL A 0 (ones n ++ bdecr b)
rTail' {n} {A} {End} ⦃ () ⦄ ral
rTail' {n} {A} {One b} ⦃ here ⦄ (Cons₁ t ral) = joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym (len-ones {n})) (Cons₀ ral))
rTail' {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) = subst (RAL A 0) (subst (λ z → One (ones n ++ bdecr b) ≡ (ones n ++ z)) (sym (NonZeroB→bdecr-Zero≡One-bdecr b nz)) (++-congr n (bdecr b))) (rTail' {suc n} {A} {b} ⦃ nz ⦄ ral)

rTail : {A : Set} {b : Bin} ⦃ _ : NonZeroB b ⦄ → RAL A 0 b → RAL A 0 (bdecr b)
rTail {A} {b} ⦃ nz ⦄ ral = rTail' {zero} {A} {b} ⦃ nz ⦄ ral


-- 
-- Function graph for tail
-- 
-- We cannot compute the tail of an empty list, so the Cons₀ case requires
-- a NonZeroB instance of the corresponding Bin. The resulting RAL always
-- starts at index 0, because:
-- * The input-RAL started with a Cons₁, we simply replaced it with a Cons₀
-- * The input-RAL started with a sequence of zeros, which we had to fill with the pieces
--   from the first encountered tree.
-- 
-- Note: The input does not need to start at index 0. Enforcing this might have made the
--       theorems that follow easier to prove. As a result, the function graph is also
--       not recursive.
--       An alternative approach could have been to make multiple function graphs (similar
--       to increment/ decrement graphs for the lazy counter). This might have given a cleaner
--       solution.
-- 
data RTail {n : ℕ} {A : Set} : {b b' : Bin} → RAL A n b → RAL A 0 b' → Set where
  rtail-zero : {b : Bin} {ral : RAL A (suc n) b} ⦃ nz : NonZeroB b ⦄ → RTail (Cons₀ ral) (rTail' ⦃ nz ⦄ ral)
  rtail-one : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} → RTail (Cons₁ t ral) (rTail' ⦃ here ⦄ (Cons₁ t ral))



-- 
-- The cost of a call to rtail
-- 
-- Similarly to decrementing a binary number, we set the cost equal to
-- the number of leading zeros plus one. In practice, we scan the RAL
-- until we encounter the first tree. This tree is broken up into exactly
-- as many pieces as there are leading zeros. Debatably, we could also
-- add a cost of 1 for scanning each zero, doubling the current cost.
-- However, this is still linear and would not affect the proof of
-- constant amortized complexity, as we can modify the notion of credit
-- to be 2 times the number of zeros. It would simply increase the
-- constant bound to 4 (see `double-the-cost-and-credit`).
-- 
cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail ral ral' → ℕ
cost-rtail {_} {_} {b} g = suc (countLeadingZeros (simpl b))

-- 
-- Credit-function for RTail
-- 
-- Just like with RCons/BSucc, we define the credit
-- of a RAL in the context of RTail like we do for
-- BDecr: the total number of zeros (empty slots).
-- 
credit-rtail : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
credit-rtail Nil = 0
credit-rtail (Cons₁ x ral) = credit-rtail ral
credit-rtail {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral ral
... | End | Nil = zero
... | _ | _ = suc (credit-rtail {suc n} {A} {b} ral)

amortized-cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail ral ral' → ℕ
amortized-cost-rtail {_} {_} {b} {b'} {ral} {ral'} g = cost-rtail g + credit-rtail {_} {_} {_} ral' ∸ credit-rtail {_} {_} {_} ral

-- 
-- LEMMA (see description of `cost-rtail`)
-- 
-- 
double-the-cost-and-credit : (cst crdt crdt' : ℕ) → cst + crdt ∸ crdt' ≤ 2 → cst * 2 + crdt * 2 ∸ crdt' * 2 ≤ 4
double-the-cost-and-credit cst crdt crdt' H rewrite sym (*-distribʳ-+ 2 cst crdt) rewrite sym (*-distribʳ-∸ 2 (cst + crdt) crdt') = m≤n→m*k≤n*k (cst + crdt ∸ crdt') 2 2 H



--
-- Helper lemmas
-- 
-- 


-- 
-- LEMMA: The credit of a RAL in the context of the tail
--        operation is indeed the number of zeros (after simplifying).
-- 
-- This also shows correctness of the function `credit-rtail`.
-- 
credit-rtail=countZeros : {n : ℕ} {A : Set} {b : Bin} → (ral : RAL A n b) → credit-rtail ral ≡ countZeros (simpl b)
credit-rtail=countZeros Nil = refl
credit-rtail=countZeros (Cons₁ x ral) = credit-rtail=countZeros ral
credit-rtail=countZeros {n} {A} {Zero b} (Cons₀ ral) with simpl b in eq | simpl-ral ral
... | End | Nil = refl
... | Zero b' | Cons₀ ral' = cong suc (credit-rtail ral ≡⟨ credit-rtail=countZeros ral ⟩ countZeros (simpl b) ≡⟨ cong countZeros eq ⟩ refl)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
... | One b' | Cons₁ x ral' = cong suc (credit-rtail ral ≡⟨ credit-rtail=countZeros ral ⟩ countZeros (simpl b) ≡⟨ cong countZeros eq ⟩ refl)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- LEMMA: The credit of two concatenated RALs is equivalent to
--        the number of zeros in the simplified result.
-- 
-- Intuitively, this makes sense, but it is not easy to prove (evidently). Hence a lemma.
-- 
credit-rtail[joinT]=countZeros-joinT : {n : ℕ} {A : Set} {b b' : Bin} → (ral : RAL A n b) → (ral' : RAL A (n + binLength b) b') → credit-rtail (joinT ral ral') ≡ countZeros (simplMaybe b b') + countZeros (simpl b')
credit-rtail[joinT]=countZeros-joinT {n} {A} {End} {b'} Nil ral' =
  begin
    credit-rtail (joinT Nil ral')
  ≡⟨ subst-app credit-rtail (n+0≡n n) ral' ⟩
    credit-rtail ral'
  ≡⟨⟩
    credit-rtail {n} {A} Nil + credit-rtail ral'
  ≡⟨ cong (credit-rtail {n} {A} Nil +_) (credit-rtail=countZeros {n + binLength End} {A} {b'} ral') ⟩
    credit-rtail {n} {A} Nil + countZeros (simpl b')
  ≡⟨ cong (_+ countZeros (simpl b')) refl ⟩
    countZeros End + countZeros (simpl b')
  ≡⟨ cong (_+ countZeros (simpl b')) (cong countZeros (sym (simplMaybe-End b'))) ⟩
    countZeros (simplMaybe End b') + countZeros (simpl b')
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    simplMaybe-End : (b'' : Bin) → simplMaybe End b'' ≡ End
    simplMaybe-End End = refl
    simplMaybe-End (Zero b'') with simpl (Zero b'')
    ... | End = refl
    ... | Zero _ = refl
    ... | One _ = refl
    simplMaybe-End (One b'') with simpl (One b'')
    ... | End = refl
    ... | Zero _ = refl
    ... | One _ = refl
credit-rtail[joinT]=countZeros-joinT {n} {A} {One b} {b'} (Cons₁ x ral) ral' =
  begin
    credit-rtail (joinT (Cons₁ x ral) ral')
  ≡⟨⟩
    credit-rtail (joinT ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral'))
  ≡⟨ credit-rtail[joinT]=countZeros-joinT {suc n} {A} {b} {b'} ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral') ⟩
    countZeros (simplMaybe b b') + countZeros (simpl b')
  ≡⟨ cong (_+ countZeros (simpl b')) (helper b b') ⟩
    countZeros (simplMaybe (One b) b') + countZeros (simpl b')
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    helper : (b b' : Bin) → countZeros (simplMaybe b b') ≡ countZeros (simplMaybe (One b) b')
    helper b End = refl
    helper b (One b') = refl
    helper b (Zero b') with simpl b'
    ... | End = refl
    ... | Zero b'' = refl
    ... | One b'' = refl
credit-rtail[joinT]=countZeros-joinT {n} {A} {Zero b} {b'} (Cons₀ ral) ral' =
  begin
    credit-rtail (joinT (Cons₀ ral) ral')
  ≡⟨⟩
    credit-rtail (Cons₀ ((joinT ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral'))))
  ≡⟨ credit-rtail=countZeros {n} {A} {Zero (b ++ b')} (Cons₀ ((joinT ral (subst (λ z → RAL A z b') (+-suc n (binLength b)) ral')))) ⟩
    countZeros (simpl (Zero (b ++ b')))
  ≡⟨ distrib-countZeros-simplMaybe (Zero b) b' ⟩
    countZeros (simplMaybe (Zero b) b') + countZeros (simpl b')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning



-- 
-- THEOREM: The amortized cost of the tail operation is bounded by a constant
-- 
-- 
amortized-cost-rtail-bound : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → (g : RTail ral ral') → amortized-cost-rtail g ≤ 2
amortized-cost-rtail-bound {n} {A} {Zero b} {_} {Cons₀ ral} {_} rtail-zero =
  begin
    amortized-cost-rtail {n} {A} {Zero b} {One (ones n ++ bdecr b)} {Cons₀ ral} {rTail' ral} rtail-zero
  ≡⟨⟩
    cost-rtail {n} {A} {Zero b} {One (ones n ++ bdecr b)} (rtail-zero {_} {_} {_} {ral}) + credit-rtail (rTail' ral) ∸ credit-rtail (Cons₀ ral)
  ≡⟨⟩
    suc (countLeadingZeros (simpl (Zero b))) + credit-rtail (rTail' ral) ∸ credit-rtail (Cons₀ ral)
  ≡⟨ cong (suc (countLeadingZeros (simpl (Zero b))) + credit-rtail (rTail' ral) ∸_) (credit-rtail=countZeros {n} {A} {Zero b} (Cons₀ ral)) ⟩
    suc (countLeadingZeros (simpl (Zero b))) + credit-rtail (rTail' ral) ∸ countZeros (simpl (Zero b))
  ≡⟨ cong (_∸ countZeros (simpl (Zero b))) (cong (suc (countLeadingZeros (simpl (Zero b))) +_) (credit-rtail=countZeros {0} {A} {ones (suc n) ++ bdecr b} (rTail' ral))) ⟩
    suc (countLeadingZeros (simpl (Zero b))) + countZeros (simpl (ones (suc n) ++ bdecr b)) ∸ countZeros (simpl (Zero b))
  ≡⟨ cong (_∸ countZeros (simpl (Zero b))) (cong (suc (countLeadingZeros (simpl (Zero b))) +_) (cong countZeros (simpl[ones++b]=simpl[b] (suc n) (bdecr b)))) ⟩
    suc (countLeadingZeros (simpl (Zero b))) + countZeros (ones (suc n) ++ simpl (bdecr b)) ∸ countZeros (simpl (Zero b))
  ≡⟨ cong (_∸ countZeros (simpl (Zero b))) (cong (suc (countLeadingZeros (simpl (Zero b))) +_) (countZeros[ones++b]=countZeros[b] (suc n) (simpl (bdecr b)))) ⟩
    suc (countLeadingZeros (simpl (Zero b))) + countZeros (simpl (bdecr b)) ∸ countZeros (simpl (Zero b))
  ≤⟨ helper b ⟩
    2
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (b' : Bin) → ⦃ nz : NonZeroB b' ⦄ → suc (countLeadingZeros (simpl (Zero b'))) + countZeros (simpl (bdecr b')) ∸ countZeros (simpl (Zero b')) ≤ 2
    helper End = s≤s z≤n
    helper (One b') with simpl-Zero=NonZeroB-or-End b'
    ... | inj₁ (eq , nz) rewrite eq =
      begin
        2+ (countZeros (simpl b')) ∸ countZeros (simpl b')
      ≡⟨ +-∸-assoc 2 {countZeros (simpl b')} {countZeros (simpl b')} (n≤n (countZeros (simpl b'))) ⟩
        2+ ((countZeros (simpl b')) ∸ countZeros (simpl b'))
      ≡⟨ cong 2+ (n∸n≡0 (countZeros (simpl b'))) ⟩
        2
      ∎
      where open Data.Nat.Properties.≤-Reasoning
    ... | inj₂ eq rewrite eq = ≤-trans (m∸n≤m 1 (countZeros (simpl b'))) (s≤s z≤n)
    helper (Zero b') ⦃ there nz ⦄ rewrite NonZeroB⇒simpl-Zero-comm (Zero b') (there (there nz)) rewrite NonZeroB→bdecr-Zero≡One-bdecr b' nz = helper b' ⦃ nz ⦄
amortized-cost-rtail-bound {n} {A} {One b} {_} {Cons₁ t ral} {_} rtail-one =
  begin
    amortized-cost-rtail {n} {A} {One b} {ones n ++ Zero b} {Cons₁ t ral} {joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))} rtail-one
  ≡⟨⟩
    cost-rtail {n} {A} {One b} {ones n ++ Zero b} {Cons₁ t ral} {_} rtail-one + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail (Cons₁ t ral)
  ≡⟨⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail (Cons₁ t ral)
  ≡⟨⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail ral
  ≡⟨ cong (1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸_) (credit-rtail=countZeros ral) ⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ countZeros (simpl b)
  ≡⟨ cong (_∸ countZeros (simpl b)) (cong suc (credit-rtail[joinT]=countZeros-joinT {0} {A} {ones n} {Zero b} (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral)))) ⟩
    suc (countZeros (simplMaybe (ones n) (Zero b)) + countZeros (simpl (Zero b))) ∸ countZeros (simpl b)
  ≡⟨ cong (_∸ countZeros (simpl b)) (cong suc (sym (distrib-countZeros-simplMaybe (ones n) (Zero b)))) ⟩
    suc (countZeros (simpl (ones n ++ Zero b))) ∸ countZeros (simpl b)
  ≡⟨ cong (_∸ countZeros (simpl b)) (cong suc (cong countZeros (simpl[ones++b]=simpl[b] n (Zero b)))) ⟩
    suc (countZeros (ones n ++ simpl (Zero b))) ∸ countZeros (simpl b)
  ≡⟨ cong (_∸ countZeros (simpl b)) (cong suc (countZeros[ones++b]=countZeros[b] n (simpl (Zero b)))) ⟩
    suc (countZeros (simpl (Zero b))) ∸ countZeros (simpl b)
  ≤⟨ helper b ⟩
    2
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (b : Bin) → suc (countZeros (simpl (Zero b))) ∸ countZeros (simpl b) ≤ 2
    helper End = s≤s z≤n
    helper (One b) =
      begin
        suc (countZeros (simpl (Zero (One b)))) ∸ countZeros (simpl b)
      ≡⟨⟩
        2+ (countZeros (simpl b)) ∸ countZeros (simpl b)
      ≡⟨ +-∸-assoc 2 (n≤n (countZeros (simpl b))) ⟩
        2+ ((countZeros (simpl b)) ∸ countZeros (simpl b))
      ≡⟨ cong 2+ (n∸n≡0 (countZeros (simpl b))) ⟩
        2
      ∎
      where open Data.Nat.Properties.≤-Reasoning
    helper (Zero b) with simpl-Zero=NonZeroB-or-End b
    ... | inj₁ (eq , nz) rewrite eq = helper-helper (countZeros (simpl b))
      where
        helper-helper : (n : ℕ) → 2+ n ∸ n ≤ 2
        helper-helper n =
          begin
            2+ n ∸ n
          ≡⟨ +-∸-assoc 2 (n≤n n) ⟩
            2+ (n ∸ n)
          ≡⟨ cong 2+ (n∸n≡0 n) ⟩
            2
          ∎
          where open Data.Nat.Properties.≤-Reasoning
    ... | inj₂ eq rewrite eq = s≤s z≤n
