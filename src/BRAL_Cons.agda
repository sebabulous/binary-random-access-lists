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
open import BRALs


-- 
-- Amortized complexity of the cons-operation on RALs.
-- 
-- We show that the amortized complexity of prepending an element
-- (using the cons-function) is bound by a constant. We show that
-- that there is a close relation with the bsucc operation on binary
-- numbers.
-- 





-- 
-- Insert a tree into the RAL
-- 
-- By construction, the tree always fits exactly at the
-- current index. If there is already a tree present,
-- we simply combine the two and attempt to insert it
-- at the next position, leaving the current position empty.
-- This behaviour is very similar to incrementing a binary
-- number, where combining/ forwarding the trees is like
-- carrying a one.
-- 
consT : {n : ℕ} {A : Set} {b : Bin} → Tree A n → RAL A n b → RAL A n (bsucc b)
consT t Nil = Cons₁ t Nil
consT t (Cons₀ ral) = Cons₁ t ral
consT t (Cons₁ t' ral) = Cons₀ (consT (Node t t') ral)

-- 
-- Insert an element into the RAL
-- 
-- This is done by converting the element to a tree (leaf)
-- and then calling `consT`
-- 
cons : {A : Set} {b : Bin} → A → RAL A 0 b → RAL A 0 (bsucc b)
cons x ral = consT (Leaf x) ral

-- 
-- Function graph for the cons operation on RALs
-- 
-- Note that we assume the input to be a tree instead of a single
-- element, which is necesary to make recursion possible. Converting
-- an element to a tree of size 1 (Leaf) is a trivial operation, so
-- this assumption seems fair.
-- 
data RCons {n : ℕ} {A : Set} : {b b' : Bin} → Tree A n → RAL A n b → RAL A n b' → Set where
  rcons-end : {t : Tree A n} →
    RCons t Nil (Cons₁ t Nil)
  rcons-zero : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} →
    RCons t (Cons₀ ral) (Cons₁ t ral)
  rcons-one : {b : Bin} {t : Tree A n} {t' : Tree A n} {ral : RAL A (suc n) b} →
    RCons (Node t t') ral (consT (Node t t') ral) → RCons t (Cons₁ t' ral) (Cons₀ (consT (Node t t') ral))

-- 
-- Cost-function for RCons
-- 
-- If we are at an empty position (which could be the end), we
-- simply insert the tree at the current position at cost 1.
-- Otherwise, we merge the inserted tree with the tree (cost 1)
-- at the current position and attempt inserting at the next
-- position.
-- 
cost-rcons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} → RCons t ral ral' → ℕ
cost-rcons rcons-end = 1
cost-rcons rcons-zero = 1
cost-rcons (rcons-one g) = 1 + cost-rcons g

-- 
-- Credit-function for RCons
-- 
-- We consider the number of leading ones (occupied slots)
-- as the credit in the context of the cons operation.
-- This is similar to the notion of credit in the context
-- computing the successor of a Bin.
-- 
credit-rcons : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
credit-rcons Nil = 0
credit-rcons (Cons₁ _ ral) = 1 + credit-rcons ral
credit-rcons (Cons₀ ral) = credit-rcons ral


-- 
-- Amortized cost-function for RCons
-- 
-- Defined as usual.
-- 
amortized-cost-RCons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → ℕ
amortized-cost-RCons {_} {_} {_} {_} {_} {ral} {ral'} g = cost-rcons g + credit-rcons ral' ∸ credit-rcons ral



-- 
-- LEMMA(s): Correctness of `RCons`
-- 
-- `RCons` is correct by design, so this is a trivial proof.
-- It also extends to 'regular' cons, where an element is
-- inserted instead of a tree.
-- 
rcons-correct : {A : Set} {n : ℕ} {b : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n (bsucc b)} → RCons t ral ral' → consT t ral ≡ ral'
rcons-correct rcons-end = refl
rcons-correct rcons-zero = refl
rcons-correct (rcons-one x) = refl

cons-correct : {A : Set} {b : Bin} {x : A} {ral : RAL A 0 b} {ral' : RAL A 0 (bsucc b)} → RCons (Leaf x) ral ral' → cons x ral ≡ ral'
cons-correct rcons-end = refl
cons-correct rcons-zero = refl
cons-correct (rcons-one rcons) = refl


-- 
-- LEMMA: The notion of credit in the context of RCons and
-- BSucc is equivalent.
-- 
-- 
credit-rcons≡credit-bsucc : {n : ℕ} {A : Set} {b : Bin} (ral : RAL A n b) → credit-rcons ral ≡ bsucc-credit b
credit-rcons≡credit-bsucc Nil = refl
credit-rcons≡credit-bsucc (Cons₁ x ral) = cong suc (credit-rcons≡credit-bsucc ral)
credit-rcons≡credit-bsucc (Cons₀ ral) = credit-rcons≡credit-bsucc ral

-- 
-- LEMMA: The cost of rcons on a RAL is equal to that of
--          bsucc on the corresponding binary number
-- 
--
cost-rcons≡cost-bsucc :
  {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') →
  (g' : BSucc b b') →
  cost-rcons g ≡ bsucc-cost g'
cost-rcons≡cost-bsucc {n} {A} {End} {One b'} {t} {ral} {ral'} rcons-end bsucc-end = refl
cost-rcons≡cost-bsucc {n} {A} {Zero b} {One b'} {t} {ral} {ral'} rcons-zero bsucc-zero = refl
cost-rcons≡cost-bsucc {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') = cong suc (cost-rcons≡cost-bsucc {suc n} {A} {b} {bsucc b} {Node t t'} {ral} g g')









-- 
-- Main theorems
-- 



-- 
-- THEOREM: The amortized cost of rcons on a RAL is equal to that of bsucc on the corresponding binary number
-- 
-- 
amortized-cost-BSucc-≡-amortized-cost-RCons :
  {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → (g' : BSucc b b') →
  (amortized-cost-RCons {n} {A} {b} {b'} {t} {ral} {ral'} g) ≡ (bsucc-amortized-cost g')
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {End} {One End} {t} {Nil} {Cons₁ t Nil} rcons-end bsucc-end = refl
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero bsucc-zero =
  begin
    amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero
  ≡⟨⟩
    2 + credit-rcons ral ∸ credit-rcons ral
  ≡⟨ +-∸-assoc 2 {credit-rcons ral} {credit-rcons ral} (≡⇒≤ refl) ⟩
    2 + (credit-rcons ral ∸ credit-rcons ral)
  ≡⟨ cong (λ z → 2 + (z ∸ z)) (credit-rcons≡credit-bsucc ral) ⟩
    2 + (bsucc-credit b ∸ bsucc-credit b)
  ≡⟨ sym (+-∸-assoc 2 {bsucc-credit b} {bsucc-credit b} (≡⇒≤ refl)) ⟩
    2 + bsucc-credit b ∸ bsucc-credit b
  ≡⟨⟩
    bsucc-amortized-cost {Zero b} {One b} bsucc-zero
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') =
  begin
    amortized-cost-RCons (rcons-one {n} {A} {b} {t} g)
  ≡⟨⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + credit-rcons ral)
  ≡⟨ cong (λ z →  1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + z)) (credit-rcons≡credit-bsucc ral) ⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)
  ≡⟨ cong (λ z → 1 + z + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)) (cost-rcons≡cost-bsucc {suc n} {A} {b} {bsucc b} g g') ⟩
    1 + bsucc-cost g' + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)
  ≡⟨ cong (λ z → 1 +  bsucc-cost g' + z ∸ (1 + bsucc-credit b)) (credit-rcons≡credit-bsucc (consT (Node t t') ral)) ⟩
    1 + bsucc-cost g' + bsucc-credit (bsucc b) ∸ (1 + bsucc-credit b)
  ≡⟨⟩
    bsucc-amortized-cost (bsucc-one {b} g')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- THEOREM: The amortized cost of rcons is constant (which of course follows directly from the theorem above)
-- 
-- 
amortized-cost-RCons-const : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → cost-rcons g + credit-rcons ral' ≡ 2 + credit-rcons ral
amortized-cost-RCons-const rcons-end = refl
amortized-cost-RCons-const rcons-zero = refl
amortized-cost-RCons-const (rcons-one {b} {t} {t'} {ral} g) = begin
    cost-rcons (rcons-one g) + credit-rcons (Cons₀ (consT (Node t t') ral))
  ≡⟨⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral)
  ≡⟨ +-assoc 1 (cost-rcons g) (credit-rcons (consT (Node t t') ral)) ⟩
    1 + (cost-rcons g + credit-rcons (consT (Node t t') ral))
  ≡⟨ cong suc (amortized-cost-RCons-const g) ⟩
    1 + (2 + credit-rcons ral)
  ≡⟨⟩
    2 + credit-rcons (Cons₁ t ral)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
