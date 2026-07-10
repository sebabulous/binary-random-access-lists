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

-- 
-- Binary Random Access Lists
-- 
-- RALs are parametrized by:
-- * The type of element they contain
-- * The index of the current tree (0, 1, ...)
-- * A binary number describing exactly which tree-slots are full (1) or empty (0)
-- 
data RAL A : ℕ → Bin → Set where
  Nil : {n : ℕ} → RAL A n End
  Cons₁ : {n : ℕ} {b : Bin} → Tree A n → RAL A (suc n) b → RAL A n (One b)
  Cons₀ : {n : ℕ} {b : Bin} → RAL A (suc n) b → RAL A n (Zero b)


-- 
-- Count the number of elements in a RAL (not the number of Trees)
-- 
-- 
length : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
length Nil = zero
length (Cons₁ t ral) = treeLength t + length ral
length (Cons₀ ral) = length ral
