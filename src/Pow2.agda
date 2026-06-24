open import Data.Nat
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; subst ; sym)
open import Data.Nat.Properties
open import Data.Product
  using (∃ ; _,_)
open import Data.Nat.DivMod
  using ([m+kn]%n≡m%n)

open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- Some helper functions
-- 
-- 

n+0≡n : (n : ℕ) → n + 0 ≡ n
n+0≡n zero = refl
n+0≡n (suc n) = cong suc (n+0≡n n)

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




--
-- Powers of two
-- These are used throughout the project, so it makes sense to define some useful lemmas.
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

0<2^n : (n : ℕ) → 0 < 2^ n
0<2^n zero = s≤s z≤n
0<2^n (suc n) = <-trans (0<2^n n) (n<n+m (1 * (2^ n)) (2^ n) (subst (0 <_) (sym (+-comm (2^ n) zero)) (0<2^n n)))


2^n≡suc-m : {n : ℕ} → ∃ λ m → 2^ n ≡ suc m
2^n≡suc-m {zero} = 0 , refl
2^n≡suc-m {suc n} with 2^n≡suc-m {n}
... | n' , snd = suc (n' + n') , subst (λ z → z + (z + 0) ≡ suc (suc (n' + n'))) (sym snd) (cong suc (begin
    n' + (suc n' + 0)
  ≡⟨ subst (λ z → n' + z ≡ n' + suc n') (sym (n+0≡n (suc n'))) refl ⟩
    n' + suc n'
  ≡⟨ +-suc n' n' ⟩
    suc (n' + n')
  ∎))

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
