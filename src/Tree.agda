open import Data.Nat

data Tree A : ℕ → Set where
  Leaf : A → Tree A 0
  Node : {n : ℕ} → Tree A n → Tree A n → Tree A (suc n)

len : {n : ℕ} {A : Set} → Tree A n → ℕ
len (Leaf _) = 1
len (Node l r) = len l + len r

data Path : ℕ → Set where
  Here : Path 0
  Left : {n : ℕ} → Path n → Path (suc n)
  Right : {n : ℕ} → Path n → Path (suc n)

lookup : {n : ℕ} {A : Set} → Tree A n → Path n → A
lookup (Leaf x) Here = x
lookup (Node t₁ t₂) (Left p) = lookup t₁ p
lookup (Node t₁ t₂) (Right p) = lookup t₂ p

