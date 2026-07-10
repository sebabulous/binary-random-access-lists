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
-- Complexity of lookup
-- 
-- In this section we show that `2^ (cost-lookup l) ≤ 2 * (length ral)`.
-- 
-- In other words: the cost of performing a lookup on a RAL is at most
-- logarithmic in the number of elements. It is well known that traversing
-- a (balanced) tree has a cost that is logarithmic in the number of leafs.
-- In the case of RALs, we need to also find the tree that contains the
-- element. However, RALs are constructed such that the cost for this is
-- also at most logarithmic in the number of elements.
-- 
--

-- 
-- Position of an element in a RAL
-- 
-- Pos first describes the tree in which an element can be found.
-- It then contains a `Path`, which describes the exact location
-- within that tree (through Left/Right).
-- 
data Pos n : Bin → Set where
  Here : {b : Bin} → Path n → Pos n (One b)
  There₀ : {b : Bin} → Pos (suc n) b → Pos n (Zero b)
  There₁ : {b : Bin} → Pos (suc n) b → Pos n (One b)


lookup : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → Pos n b → A
lookup (Cons₁ t ral) (Here p) = treeLookup t p
lookup (Cons₁ t ral) (There₁ pos) = lookup ral pos
lookup (Cons₀ ral) (There₀ pos) = lookup ral pos

-- Function graph for lookup in a tree.
data LookupT {A : Set} : (n : ℕ) → Path n → Tree A n → A → Set where
  lookup-leaf : {x : A} → LookupT 0 Here (Leaf x) x
  lookup-left : {n : ℕ} {p : Path n} {t₁ t₂ : Tree A n} → LookupT n p t₁ (treeLookup t₁ p) → LookupT (suc n) (Left p) (Node t₁ t₂) (treeLookup t₁ p)
  lookup-right : {n : ℕ} {p : Path n} {t₁ t₂ : Tree A n} → LookupT n p t₂ (treeLookup t₂ p) → LookupT (suc n) (Right p) (Node t₁ t₂) (treeLookup t₂ p)

-- Function graph for lookup in a RAL.
data Lookup {A : Set} : (n : ℕ) → (b : Bin) → Pos n b → RAL A n b → A → Set where
  lookup-here : {n : ℕ} {b : Bin} {t : Tree A n} {p : Path n} {ral : RAL A (suc n) b} →
    LookupT {A} n p t (treeLookup t p) → Lookup n (One b) (Here p) (Cons₁ t ral) (treeLookup t p)
  lookup-there₀ : {n : ℕ} {b : Bin} {ral : RAL A (suc n) b} {p : Path n} {t : Tree A n} {pos : Pos (suc n) b} →
    Lookup (suc n) b pos ral (lookup ral pos) → Lookup n (Zero b) (There₀ pos) (Cons₀ ral) (lookup ral pos)
  lookup-there₁ : {n : ℕ} {b : Bin} {ral : RAL A (suc n) b} {p : Path n} {t : Tree A n} {t' : Tree A n} {pos : Pos (suc n) b} →
    Lookup (suc n) b pos ral (lookup ral pos) → Lookup n (One b) (There₁ pos) (Cons₁ t' ral) (lookup ral pos)

-- Cost-function for finding an element in a tree. This is equivalent to the depth of the tree.
cost-find-tree : {A : Set} {x : A} {n : ℕ} {p : Path n} {t : Tree A n} → LookupT {A} n p t x → ℕ
cost-find-tree {A} {x} {n} {p} {t} lookup-leaf = 0
cost-find-tree {A} {x} {suc n} {Left p} {Node t _} (lookup-left l) = suc (cost-find-tree {A} {x} {n} {p} {t} l)
cost-find-tree {A} {x} {suc n} {Right p} {Node _ t} (lookup-right l) = suc (cost-find-tree {A} {x} {n} {p} {t} l)

-- Cost-function for finding the correct tree, this is equivalent to the index of that tree.
cost-lookup : {A : Set} {x : A} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} → Lookup {A} n b pos ral x → ℕ
cost-lookup {A} {x} {n} {One b} {Here p} (lookup-here l) = cost-find-tree l
cost-lookup {A} {x} {n} {Zero b} {There₀ pos} (lookup-there₀ l) = suc (cost-lookup l)
cost-lookup {A} {x} {n} {b} {pos} (lookup-there₁ l) = suc (cost-lookup l)


len-tree≡2^depth : {A : Set} {n : ℕ} → (t : Tree A n) → treeLength t ≡ 2^ n
len-tree≡2^depth {A} {zero} (Leaf x) = refl
len-tree≡2^depth {A} {suc n} (Node t₁ t₂) with len-tree≡2^depth t₁ | len-tree≡2^depth t₂
... | P₁ | P₂ rewrite P₁ rewrite P₂ = subst (λ z → 2^ n + 2^ n ≡ 2^ n + z) (sym (n+0≡n (2^ n))) refl

-- 
-- Given a Path through a Tree (to an element in that Tree), compute
-- the cost of traversing that path
-- 
traverseTreeCost : {n : ℕ} → Path n → ℕ
traverseTreeCost Here = 0
traverseTreeCost (Left p) = suc (traverseTreeCost p)
traverseTreeCost (Right p) = suc (traverseTreeCost p)

-- 
-- Given a position (Pos) in a Bin, compute the cost of traversing
-- the Tree at that position.
-- 
-- This is equivalent to calling `traverseTreeCost` on the tree at the given position.
-- 
traverseTreeCost' : {n : ℕ} {b : Bin} → Pos n b → ℕ
traverseTreeCost' (Here p) = traverseTreeCost p
traverseTreeCost' (There₀ pos) = traverseTreeCost' pos
traverseTreeCost' (There₁ pos) = traverseTreeCost' pos

-- 
-- Given a position (Pos) in a Bin, compute the cost of locating
-- that position.
-- 
locateTreeCost : {n : ℕ} {b : Bin} → Pos n b → ℕ
locateTreeCost {n} {b} (Here x) = 0
locateTreeCost {n} {b} (There₀ pos) = suc (locateTreeCost pos)
locateTreeCost {n} {b} (There₁ pos) = suc (locateTreeCost pos)


fromBin-zeros-one : (n : ℕ) → fromBin (zeros n ++ One End) ≡ 2^ n
fromBin-zeros-one n = go 0 n
  where
    go : (m n : ℕ) → fromBin' m (zeros n ++ One End) ≡ 2^ (m + n)
    go zero zero = refl
    go zero (suc n) = go 1 n
    go (suc m) zero rewrite n+0≡n m rewrite n+0≡n (2^ m + (2^ m + 0)) = refl
    go (suc m) (suc n) =
      begin
        fromBin' (suc m) (zeros (suc n) ++ One End)
      ≡⟨⟩
        fromBin' (suc m) (Zero (zeros n ++ One End))
      ≡⟨⟩
        fromBin' (2+ m) (zeros n ++ One End)
      ≡⟨ go (2+ m) n ⟩
        2^ (2+ m + n)
      ≡⟨ subst (λ z → 2^ z ≡ 2^ (suc m + suc n)) (+-suc (suc m) n) refl ⟩
        2^ (suc m + suc n)
      ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- Compute the Bin corresponding to a Pos
-- 
-- 
pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → Bin
pos2bin (Here x) = One End
pos2bin (There₀ pos) = Zero (pos2bin pos)
pos2bin (There₁ pos) = One (pos2bin pos)

-- 
-- LEMMA: Locating a tree costs as much as the
-- length of the Bin corresponding to the Pos + 1.
-- 
-- 
locateTreeCost=length-pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → suc (locateTreeCost pos) ≡ binLength (pos2bin pos)
locateTreeCost=length-pos2bin (Here _) = refl
locateTreeCost=length-pos2bin (There₀ pos) = cong suc (locateTreeCost=length-pos2bin pos)
locateTreeCost=length-pos2bin (There₁ pos) = cong suc (locateTreeCost=length-pos2bin pos)

2^-length=zeros-one : {b : Bin} → 2^ (binLength b) ≡ fromBin (zeros (binLength b) ++ One End)
2^-length=zeros-one {b} rewrite sym (fromBin-zeros-one (binLength b)) = refl


pow2-locateTreeCost-helper-5 : {m n : ℕ} {b : Bin} → (H : suc m ≤ n) → (pos : Pos n b) → fromBin' m (zeros (binLength (pos2bin pos)) ++ One End) ≤ fromBin' n (pos2bin pos)
pow2-locateTreeCost-helper-5 {m} {n} {End} H ()
pow2-locateTreeCost-helper-5 {m} {n} {One b} H (Here x) rewrite n+0≡n (2^ (suc m)) rewrite n+0≡n (2^ n) = pow2-≤ {suc m} {n} H
pow2-locateTreeCost-helper-5 {m} {n} {One b} H (There₁ pos) = ≤-trans (pow2-locateTreeCost-helper-5 {suc m} {suc n} {b} (s<s H) pos) (n≤m+n (2^ n) (fromBin' (suc n) (pos2bin pos)))
pow2-locateTreeCost-helper-5 {m} {n} {Zero b} H (There₀ pos) = pow2-locateTreeCost-helper-5 {suc m} {suc n} {b} (s<s H) pos

pow2-locateTreeCost-helper-4 : {n : ℕ} {b : Bin} → (pos : Pos 0 b) → 2^ (pred (binLength (pos2bin pos))) ≤ fromBin' n (pos2bin pos)
pow2-locateTreeCost-helper-4 {n} {End} ()
pow2-locateTreeCost-helper-4 {n} {One b} (Here x) with 2^n≡suc-m {n}
... | _ , P rewrite P = s≤s z≤n
pow2-locateTreeCost-helper-4 {n} {One b} (There₁ pos) rewrite 2^-length=zeros-one {pos2bin pos} = ≤-trans (≤-trans (pow2-locateTreeCost-helper-5 {0} {1} {b} (s≤s z≤n) pos) (fromBin-index-≤ {1} {suc n} {pos2bin pos} (s≤s z≤n))) (n≤m+n (2^ n) (fromBin' (suc n) (pos2bin pos)))
pow2-locateTreeCost-helper-4 {n} {Zero b} (There₀ pos) rewrite 2^-length=zeros-one {pos2bin pos} = ≤-trans (pow2-locateTreeCost-helper-5 {0} {1} {b} (s≤s z≤n) pos) (fromBin-index-≤ {1} {suc n} {pos2bin pos} (s≤s z≤n))

-- 
-- LEMMA: The cost of locating a tree is at most the logarithm of the
--        length of a RAL, where the length or a RAL is the number of
--        elements it contains (not the number of trees).
-- 
pow2-locateTreeCost : {A : Set} {b : Bin} {pos : Pos 0 b} {ral : RAL A 0 b} → 2^ (locateTreeCost pos) ≤ length ral
pow2-locateTreeCost {A} {b} {pos} {ral} =
  subst (λ z → 2^ z ≤ length ral) (sym (suc-to-pred (locateTreeCost=length-pos2bin pos))) (subst (2^ (pred (binLength (pos2bin pos))) ≤_) (sym (length=fromBin' ral)) (≤-trans (pow2-locateTreeCost-helper-4 pos) (pos2Bin≤ {0} {0} b pos)))
  where
    length=fromBin' : {A : Set} {n : ℕ} {b : Bin} → (ral : RAL A n b) → length ral ≡ fromBin' n b
    length=fromBin' {A} {n} {End} Nil = refl
    length=fromBin' {A} {n} {One b} (Cons₁ t ral) rewrite len-tree≡2^depth t = cong (2^ n +_) (length=fromBin' {A} {suc n} {b} ral)
    length=fromBin' {A} {n} {Zero b} (Cons₀ ral) = length=fromBin' {A} {suc n} {b} ral

    pos2Bin≤ : {m n : ℕ} (b : Bin) → (pos : Pos n b) → fromBin' m (pos2bin pos) ≤ fromBin' m b
    pos2Bin≤ {m} End ()
    pos2Bin≤ {m} (One b) (Here x) = ≤-+ {2^ m} {0} {fromBin' (suc m) b} z≤n
    pos2Bin≤ {m} (One b) (There₁ pos) = ≤-+ {2^ m} {fromBin' (suc m) (pos2bin pos)} {fromBin' (suc m) b} (pos2Bin≤ b pos)
    pos2Bin≤ {m} (Zero b) (There₀ pos) = pos2Bin≤ b pos

    suc-to-pred : {m n : ℕ} → suc m ≡ n → m ≡ pred n
    suc-to-pred {zero} {zero} ()
    suc-to-pred {zero} {suc n} refl = refl
    suc-to-pred {suc m} {zero} ()
    suc-to-pred {suc m} {2+ m} refl = refl

-- 
-- LEMMA: The cost of traversing a tree to find an element is equal to the depth of that tree
-- 
-- 
traverseTreeCost'=n : {n : ℕ} (p : Path n) → traverseTreeCost p ≡ n
traverseTreeCost'=n {n} Here = refl
traverseTreeCost'=n {suc n} (Left p) = cong suc (traverseTreeCost'=n {n} p)
traverseTreeCost'=n {suc n} (Right p) = cong suc (traverseTreeCost'=n {n} p)

-- 
-- LEMMA: The cost of locating a tree is at most the logarithm of the
--        length of a RAL, where the length or a RAL is the number of
--        elements it contains (not the number of trees).
-- 
pow2-traverseTreeCost' : {A : Set} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} → 2^ (traverseTreeCost' pos) ≤ length ral
pow2-traverseTreeCost' {A} {n} {End} {()} {ral}
pow2-traverseTreeCost' {A} {n} {One b} {Here p} {Cons₁ t ral} rewrite traverseTreeCost'=n p rewrite len-tree≡2^depth t = n≤n+m (length ral) (2^ n)
pow2-traverseTreeCost' {A} {n} {One b} {There₁ pos} {Cons₁ t ral} = ≤-trans (pow2-traverseTreeCost' {A} {suc n} {b} {pos} {ral}) (n≤m+n (treeLength t) (length ral))
pow2-traverseTreeCost' {A} {n} {Zero b} {There₀ pos} {Cons₀ ral} = pow2-traverseTreeCost' {A} {suc n} {b} {pos} {ral}

-- 
-- LEMMA: The cost of traversing a tree to find an element is equal to the depth of that tree
-- 
-- Note: Similar to `traverseTreeCost'=n`, but targets a RAL-lookup instead of a Tree-path
-- 
cost-find-tree≡depth : {A : Set} {x : A} {n : ℕ} {p : Path n} → (t : Tree A n) → (l : LookupT n p t x) → cost-find-tree l ≡ n
cost-find-tree≡depth {A} {x} {n} {p} (Leaf x) lookup-leaf = refl
cost-find-tree≡depth {A} {x} {suc n} {Left p} (Node t _) (lookup-left l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)
cost-find-tree≡depth {A} {x} {suc n} {Right p} (Node _ t) (lookup-right l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)

-- 
-- LEMMA: The cost of performing a lookup is the cost of finding the correct tree + the cost of traversing that tree
-- 
-- 
cost-lookup≡parts : {A : Set} {x : A} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} (l : Lookup n b pos ral x) → cost-lookup l ≡ traverseTreeCost' pos + locateTreeCost pos
cost-lookup≡parts {_} {_} {_} {End} ()
cost-lookup≡parts {_} {_} {n} {One b} {Here p} {Cons₁ t ral} (lookup-here l) rewrite cost-find-tree≡depth t l rewrite traverseTreeCost'=n p = sym (n+0≡n n)
cost-lookup≡parts {_} {_} {n} {One b} {There₁ pos} {Cons₁ t ral} (lookup-there₁ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (traverseTreeCost' pos) (locateTreeCost pos))) (cong suc (cost-lookup≡parts {_} {_} {suc n} {b} {pos} {ral} l))
cost-lookup≡parts {_} {_} {n} {Zero b} {There₀ pos} {Cons₀ ral} (lookup-there₀ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (traverseTreeCost' pos) (locateTreeCost pos))) (cong suc (cost-lookup≡parts {_} {_} {suc n} {b} {pos} {ral} l))



--
-- THEOREM:
-- 
-- As stated in Okasaki's paper:
--  "lookup and update take at most O(log n) time to
--  find the right tree, and then at most O(log n) time to find the right element in
--  that tree, for a total of O(log n) worst-case time."
--
-- cost-lookup ≤ 2 * log n = log (n ^ 2)
--  → 2 ^ cost-lookup ≤ n ^ 2
--
lookup-cost-bound : {A : Set} {x : A} {b : Bin} {pos : Pos 0 b} {ral : RAL A 0 b} {l : Lookup 0 b pos ral x} → 2^ (cost-lookup l) ≤ length ral * length ral
lookup-cost-bound {A} {x} {b} {pos} {ral} {l} rewrite cost-lookup≡parts l rewrite 2^[m+n]≡2^m*2^n (traverseTreeCost' pos) (locateTreeCost pos) = k≤m+m≤n=>k*m≤n*n {2^ (traverseTreeCost' pos)} {2^ (locateTreeCost pos)} {length ral} (pow2-traverseTreeCost' {A} {0} {b} {pos} {ral}) (pow2-locateTreeCost {A} {b} {pos} {ral})
