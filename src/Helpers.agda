open import Data.Nat
open import Data.Empty using (⊥ ; ⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; subst ; sym)
open import Data.Nat.Properties
open import Data.Product
  using (∃ ; _,_)
open import Data.Nat.DivMod
open import Data.Sum

-- 
-- 1. Basic helper functions
-- 2. Powers of 2
-- 

-- 
-- # Basic helper functions
-- 
-- Some might already be built-in, but they are not always easy to find.
-- 


n+0≡n : (n : ℕ) → n + 0 ≡ n
n+0≡n zero = refl
n+0≡n (suc n) = cong suc (n+0≡n n)

x≡suc-n⇒x≢0 : {x y : ℕ} → x ≡ suc y → x ≡ 0 → ⊥
x≡suc-n⇒x≢0 H G = 0≢1+n (subst (0 ≡_) H (sym G))

≡⇒≤ : {m n : ℕ} → m ≡ n → m ≤ n
≡⇒≤ {zero} refl = z≤n
≡⇒≤ {suc m} refl = s≤s (≡⇒≤ refl)

n≤n : (n : ℕ) → n ≤ n
n≤n zero = z≤n
n≤n (suc n) = s≤s (n≤n n)

n≤n+m : (m n : ℕ) → n ≤ n + m
n≤n+m _ zero = z≤n
n≤n+m m (suc n) = s≤s (n≤n+m m n)

n≤m+n : (m n : ℕ) → n ≤ m + n
n≤m+n zero zero = z≤n
n≤m+n zero (suc n) = s≤s (n≤m+n zero n)
n≤m+n (suc m) zero = z≤n
n≤m+n (suc m) (suc n) = s<s (subst (n ≤_) (sym (+-suc m n)) (n≤m+n (suc m) n))

n<m+n : (m n : ℕ) → 0 < m → n < m + n
n<m+n zero zero ()
n<m+n zero (suc n) ()
n<m+n (suc m) zero (s≤s H) = s≤s z≤n
n<m+n (suc m) (suc n) (s≤s H) = s<s (n≤m+n m (suc n))

n<n+m : (m n : ℕ) → 0 < m → n < n + m
n<n+m zero zero ()
n<n+m zero (suc n) ()
n<n+m (suc m) zero (s≤s H) = s≤s H
n<n+m (suc m) (suc n) (s≤s H) = s<s (n<n+m (suc m) n (s≤s H))

≤-+ : {k m n : ℕ} → m ≤ n → k + m ≤ k + n
≤-+ {k} {zero} {zero} z≤n = n≤n (k + zero)
≤-+ {k} {zero} {suc n} z≤n rewrite n+0≡n k = n≤n+m (suc n) k
≤-+ {k} {suc m} {zero} ()
≤-+ {zero} {suc m} {suc n} (s≤s H) = s≤s H
≤-+ {suc k} {suc m} {suc n} (s≤s H) = s≤s (≤-+ {k} {suc m} {suc n} (s≤s⁻¹ (≤-+ H)))

m≤n→k≤l→k+m≤l+n : (k l m n : ℕ) → m ≤ n → k ≤ l → k + m ≤ l + n
m≤n→k≤l→k+m≤l+n zero l zero n _ _ = z≤n
m≤n→k≤l→k+m≤l+n zero l (suc m) n H G = ≤-trans H (n≤m+n l n)
m≤n→k≤l→k+m≤l+n (suc k) l zero n H G rewrite n+0≡n k = ≤-trans G (n≤n+m n l)
m≤n→k≤l→k+m≤l+n (suc k) (suc l) (suc m) (suc n) (s≤s H) (s≤s G) rewrite +-suc k m rewrite +-suc l n = s<s (s<s (m≤n→k≤l→k+m≤l+n k l m n H G))

m≤n→m*k≤n*k : (m n k : ℕ) → m ≤ n → m * k ≤ n * k
m≤n→m*k≤n*k zero zero zero z≤n = z≤n
m≤n→m*k≤n*k zero zero (suc k) z≤n = z≤n
m≤n→m*k≤n*k zero (suc n) zero z≤n = z≤n
m≤n→m*k≤n*k zero (suc n) (suc k) z≤n = z≤n
m≤n→m*k≤n*k (suc m) zero zero ()
m≤n→m*k≤n*k (suc m) zero (suc k) ()
m≤n→m*k≤n*k (suc m) (suc n) zero (s≤s H) = m≤n→m*k≤n*k m n 0 H
m≤n→m*k≤n*k (suc m) (suc n) (suc k) (s≤s H) = s≤s (m≤n→k≤l→k+m≤l+n k k (m * suc k) (n * suc k) (m≤n→m*k≤n*k m n (suc k) H) (n≤n k))

m+n*suc[m]=m+n+n*m : {m n : ℕ} → m + n * suc m ≡ m + n + n * m
m+n*suc[m]=m+n+n*m {zero} {zero} = refl
m+n*suc[m]=m+n+n*m {zero} {suc n} rewrite *-comm n 1 rewrite *-comm n 0 = refl
m+n*suc[m]=m+n+n*m {suc m} {n} rewrite *-suc n (suc m) rewrite *-suc n m = cong suc (subst (_≡ m + n + (n + n * m)) (+-assoc m n (n + n * m)) refl)

k≤m+m≤n=>k*m≤n*n : {k m n : ℕ} → k ≤ n → m ≤ n → k * m ≤ n * n
k≤m+m≤n=>k*m≤n*n {zero} {zero} {zero} z≤n z≤n = z≤n
k≤m+m≤n=>k*m≤n*n {zero} {zero} {suc n} z≤n z≤n = z≤n
k≤m+m≤n=>k*m≤n*n {zero} {suc m} {zero} z≤n ()
k≤m+m≤n=>k*m≤n*n {zero} {suc m} {suc n} z≤n (s≤s H₂) = z≤n
k≤m+m≤n=>k*m≤n*n {suc k} {zero} {zero} () H₂
k≤m+m≤n=>k*m≤n*n {suc k} {zero} {suc n} (s≤s H₁) z≤n = subst (_≤ suc (n + n * suc n)) (*-comm zero k) z≤n
k≤m+m≤n=>k*m≤n*n {suc k} {suc m} {zero} () H₂
k≤m+m≤n=>k*m≤n*n {suc k} {suc m} {suc n} (s≤s H₁) (s≤s H₂) rewrite m+n*suc[m]=m+n+n*m {m} {k} rewrite m+n*suc[m]=m+n+n*m {n} {n} = s≤s (helper {k} {m} {n} {k * m} {n * n} H₂ H₁ (k≤m+m≤n=>k*m≤n*n {k} {m} {n} H₁ H₂))
  where
    helper : {k' m' n' l r : ℕ} → m' ≤ n' → k' ≤ n' → l ≤ r → m' + k' + l ≤ n' + n' + r
    helper {zero} {zero} {zero} {l} {r} H P G = G
    helper {zero} {zero} {suc n'} {l} {r} H P G = ≤-trans G (≤-trans (n≤1+n r) (s≤s (n≤m+n (n' + suc n') r)))
    helper {zero} {suc m'} {suc n'} {l} {r} H P G = s≤s (subst (λ z → m' + zero + l ≤ z + r) (sym (+-suc n' n')) (≤-trans (helper {zero} {m'} {n'} {l} {r} (s≤s⁻¹ H) z≤n G) (n≤1+n (n' + n' + r))))
    helper {suc k'} {zero} {suc n'} {l} {r} H P G = s≤s (subst (λ z → zero + k' + l ≤ z + r) (sym (+-suc n' n')) (≤-trans (helper {k'} {zero} {n'} {l} {r} z≤n (s≤s⁻¹ P) G) (n≤1+n (n' + n' + r))))
    helper {suc k'} {suc m'} {suc n'} {l} {r} H P G = s≤s (subst (λ z → z + l ≤ n' + suc n' + r) (sym (+-suc m' k')) (subst (λ z → suc (m' + k' + l) ≤ z + r) (sym (+-suc n' n')) (s≤s (helper {k'} {m'} {n'} {l} {r} (s≤s⁻¹ H) (s≤s⁻¹ P) (G)))))

m+n+k=m+k+n : (m n k : ℕ) → m + n + k ≡ m + k + n
m+n+k=m+k+n m n k =
  begin
    m + n + k
  ≡⟨ +-assoc m n k ⟩
    m + (n + k)
  ≡⟨ cong (m +_) (+-comm n k) ⟩
    m + (k + n)
  ≡⟨ sym (+-assoc m k n) ⟩
    m + k + n
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

swap-assoc : (m n k : ℕ) → m + (n + k) ≡ n + (m + k)
swap-assoc m n k = m + (n + k) ≡⟨ sym (+-assoc m n k) ⟩ m + n + k ≡⟨ cong (_+ k) (+-comm m n) ⟩ +-assoc n m k
  where open Relation.Binary.PropositionalEquality.≡-Reasoning




-- 
-- Substitution does not affect application
-- 
-- Crucial helper lemma that proofs that an application to
-- two objects yields the same result if they are proven
-- equal through substitution.
-- 
-- Note: This function is AI-generated. It is the only AI-generated code in the project.
-- 
subst-app : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} {C : Set}
            (f : ∀ {x} → B x → C) {x y : A} (eq : x ≡ y) (v : B x) →
            f (subst B eq v) ≡ f v
subst-app f refl v = refl






--
-- The following lemmas cover that
-- * n % 2 is either 1 or 0,
-- * n % 2 = 0 if n is even, and
-- * n % 2 = 1 if n is odd
--

n%2≡0∨1 : ∀ n → (n % 2 ≡ 0) ⊎ (n % 2 ≡ 1)
n%2≡0∨1 n with n % 2 | m%n<n n 2
... | zero | s≤s H = inj₁ refl
... | suc zero | s≤s (s≤s H) = inj₂ refl

suc-n%2 : ∀ n → suc n % 2 ≡ (n % 2 + 1) % 2
suc-n%2 n =
  begin
    suc n % 2
  ≡⟨ cong (_% 2) (sym (+-comm n 1)) ⟩
    (n + 1) % 2
  ≡⟨ %-distribˡ-+ n 1 2 ⟩
    (n % 2 + 1 % 2) % 2
  ≡⟨⟩
    (n % 2 + 1) % 2
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

n%2≡0⇒suc-n%2≡1 : {n : ℕ} → n % 2 ≡ 0 → suc n % 2 ≡ 1
n%2≡0⇒suc-n%2≡1 {zero} x = refl
n%2≡0⇒suc-n%2≡1 {suc n} x = %-pred-≡0 {n} {2} x

n%2≡1⇒suc-n%2≡0 : {n : ℕ} → n % 2 ≡ 1 → suc n % 2 ≡ 0
n%2≡1⇒suc-n%2≡0 {n} P =
  begin
    suc n % 2
  ≡⟨ suc-n%2 n ⟩
    (n % 2 + 1) % 2
  ≡⟨ cong (λ z → (z + 1) % 2) P ⟩
    0
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

n%2≡0⇒pred-n%2≡1 : {n : ℕ} → suc n % 2 ≡ 0 → n % 2 ≡ 1
n%2≡0⇒pred-n%2≡1 {zero} ()
n%2≡0⇒pred-n%2≡1 {suc n} H with n % 2 in eq
... | w = n%2≡0⇒suc-n%2≡1 {n} (subst (n % 2 ≡_) H eq)

2*suc-n≡2+2*n : {n : ℕ} → 2 * suc n ≡ 2 + 2 * n
2*suc-n≡2+2*n {zero} = refl
2*suc-n≡2+2*n {suc n} = cong 2+ (
  begin
    n + 2+ (n + 0)
  ≡⟨ +-suc n (suc (n + 0)) ⟩
    suc n + suc (n + 0)
  ∎)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning




-- 
-- # Powers of 2
-- 
-- Powers of 2 have a very obvious link to binary numbers.
-- We define some abbreviations and lemmas here that will be used throughout the project.
-- 

2^_ : ℕ → ℕ
2^ 0 = 1
2^ (suc n) = 2 * (2^ n)

2^[m+n]≡2^m*2^n : (m n : ℕ) → 2^ (m + n) ≡ 2^ m * 2^ n
2^[m+n]≡2^m*2^n zero n = sym (+-identityʳ (2^ n))
2^[m+n]≡2^m*2^n (suc m) n =
  begin
    2 * 2^ (m + n)
  ≡⟨ cong (2 *_) (2^[m+n]≡2^m*2^n m n) ⟩
    2 * (2^ m * 2^ n)
  ≡⟨ sym (*-assoc 2 (2^ m) (2^ n)) ⟩
    (2 * 2^ m) * 2^ n
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

2^n+2^n : (n : ℕ) → 2^ n + 2^ n ≡ 2^ (suc n)
2^n+2^n n rewrite n+0≡n (2^ n) = refl

2^[suc-n]∸2^n≡2^n : (n : ℕ) → 2^ suc n ∸ 2^ n ≡ 2^ n
2^[suc-n]∸2^n≡2^n n =
  begin
    (2^ suc n) ∸ (2^ n)
  ≡⟨⟩
    ((2^ n) + (2^ n + 0)) ∸ (2^ n)
  ≡⟨ +-∸-assoc (2^ n) {2^ n + 0} {2^ n} (n≤n+m 0 (2^ n)) ⟩
    (2^ n) + ((2^ n) + 0 ∸ (2^ n))
  ≡⟨ cong ((2^ n) +_) (cong (_∸ (2^ n)) (+-comm (2^ n) 0)) ⟩
    (2^ n) + ((2^ n) ∸ (2^ n))
  ≡⟨ cong ((2^ n) +_) (n∸n≡0 (2^ n)) ⟩
    (2^ n) + 0
  ≡⟨ +-comm (2^ n) 0 ⟩
    (2^ n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

0<2^n : (n : ℕ) → 0 < 2^ n
0<2^n zero = s≤s z≤n
0<2^n (suc n) = <-trans (0<2^n n) (n<n+m (1 * (2^ n)) (2^ n) (subst (0 <_) (sym (+-comm (2^ n) zero)) (0<2^n n)))


2^n≡suc-m : {n : ℕ} → ∃ λ m → 2^ n ≡ suc m
2^n≡suc-m {zero} = 0 , refl
2^n≡suc-m {suc n} with 2^n≡suc-m {n}
... | n' , snd = suc (n' + n') , subst (λ z → z + (z + 0) ≡ suc (suc (n' + n'))) (sym snd) (cong suc (
  begin
    n' + (suc n' + 0)
  ≡⟨ subst (λ z → n' + z ≡ n' + suc n') (sym (n+0≡n (suc n'))) refl ⟩
    n' + suc n'
  ≡⟨ +-suc n' n' ⟩
    suc (n' + n')
  ∎))
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

pow2-≤ : {m n : ℕ} → m ≤ n → 2^ m ≤ 2^ n
pow2-≤ {zero} {zero} z≤n = s≤s z≤n
pow2-≤ {zero} {suc n} z≤n with 2^n≡suc-m {n}
... | _ , P rewrite P = s≤s z≤n
pow2-≤ {suc m} {zero} ()
pow2-≤ {suc m} {suc n} (s≤s H) = *2-≤ (2^ m) (2^ n) (pow2-≤ {m} {n} H)
  where
    *2-≤ : (m n : ℕ) → m ≤ n → 2 * m ≤ 2 * n
    *2-≤ zero zero z≤n = z≤n
    *2-≤ zero (suc n) z≤n = z≤n
    *2-≤ (suc m) zero ()
    *2-≤ (suc m) (suc n) (s≤s H) rewrite +-suc m (m + zero) rewrite +-suc n (n + zero) = s<s (s<s (*2-≤ m n H))









-- 
-- Tree
-- 
-- Definitions of a tree and a Path through a tree
-- 

data Tree A : ℕ → Set where
  Leaf : A → Tree A 0
  Node : {n : ℕ} → Tree A n → Tree A n → Tree A (suc n)

-- Number of leafs in a tree
treeLength : {n : ℕ} {A : Set} → Tree A n → ℕ
treeLength (Leaf _) = 1
treeLength (Node l r) = treeLength l + treeLength r

data Path : ℕ → Set where
  Here : Path 0
  Left : {n : ℕ} → Path n → Path (suc n)
  Right : {n : ℕ} → Path n → Path (suc n)

treeLookup : {n : ℕ} {A : Set} → Tree A n → Path n → A
treeLookup (Leaf x) Here = x
treeLookup (Node t₁ t₂) (Left p) = treeLookup t₁ p
treeLookup (Node t₁ t₂) (Right p) = treeLookup t₂ p
