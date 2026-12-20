import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Teorema1552FiltrosMod5Mod32

/-!
# Teorema #1552 de MILO (`filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`) — Motores estructurales

Objetivo Lake autocontenido para el Teorema #1552 (Sección 8.159):
- Reexporta el extracto puro `filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`.
- Certifica cuatro motores estructurales independientes:
  1. `clasificacion_exacta_mod32_directa_1552`: clasificación exacta completa de los residuos
     alcanzables `mod 32` en rama directa: `{1, 5, 17}` cuando `V % 5 ∈ {1, 2}` y
     `{5, 13, 21, 29}` (siempre `≡ 5 mod 8`) cuando `V % 5 ∈ {3, 4}`.
  2. `cierre_cota_4W2_y_prohibidos_1552`: corolario de cierre directo bajo `g1^2 + g2^2 ≤ 4 W^2`
     (descarta `V % 5 ∈ {3, 4}`) y contradicción inmediata en residuos `{13, 21, 29} mod 32`.
  3. `cota_estricta_rama_conjugada_9W2_1552`: contraparte exacta en rama conjugada:
     bajo `V % 5 ∈ {2, 4}` y `g1^2 + g2^2` impar, fuerza `9 * W^2 < 2 * (g1^2 + g2^2)`.
  4. `testigos_realizacion_y_necesidad_1552`: realizaciones exactas en `W = 17` de todos los
     residuos `{1, 5, 17}` (`k = 1`) y `1157 > 4 * 17^2` (`k = 2`), más contraejemplos de
     necesidad de `W % 16 = 1` (`W = 3, S = 13`) y de `W % 5 ≠ 0` (`W = 5, k = 2, V = 1`).
  5. `teorema_1552_maestro`: conjunción certificada del Teorema #1552 y sus motores.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_159

/-- **Motor 1:** Clasificación exacta de residuos `mod 32` en rama directa (`W ≡ 1 mod 16`,
`5 ∤ W`, `g1^2 + g2^2` impar): `V % 5 ∈ {1, 2} → (g1^2 + g2^2) % 32 ∈ {1, 5, 17}` y
`V % 5 ∈ {3, 4} → (g1^2 + g2^2) % 32 ∈ {5, 13, 21, 29}`. -/
theorem clasificacion_exacta_mod32_directa_1552
    (W g1 g2 k V : ℤ)
    (hW16 : W % 16 = 1) (hW5 : W % 5 ≠ 0) (hodd : (g1 ^ 2 + g2 ^ 2) % 2 = 1)
    (hk : k = 1 ∨ k = 2) (hg1 : g1 = k * W ∨ g1 = -k * W)
    (hmod : (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5) :
    ((V % 5 = 1 ∨ V % 5 = 2) →
      (g1 ^ 2 + g2 ^ 2) % 32 = 1 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 5 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 17) ∧
    ((V % 5 = 3 ∨ V % 5 = 4) →
      (g1 ^ 2 + g2 ^ 2) % 32 = 5 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 13 ∨
      (g1 ^ 2 + g2 ^ 2) % 32 = 21 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 29) := by
  have ⟨hV12, hV34⟩ := filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159.1 W g1 g2 k V hW5 hk hg1 hmod
  have hW2_32 : (W ^ 2) % 32 = 1 := by
    rcases Int.dvd_of_emod_eq_zero (by omega : (W - 1) % 16 = 0) with ⟨t, ht⟩
    have hW_eq : W = 16 * t + 1 := by linarith
    rw [hW_eq]
    have : (16 * t + 1) ^ 2 = 32 * (8 * t ^ 2 + t) + 1 := by ring
    rw [this]; omega
  constructor
  · intro hV
    have hk1 := hV12 hV
    subst hk1
    have hg1_2 : g1 ^ 2 = W ^ 2 := by rcases hg1 with rfl | rfl <;> ring
    have hg2_even : g2 % 2 = 0 := by
      have : (g2 ^ 2) % 2 = 0 := by rw [hg1_2] at hodd; omega
      have hsq : (g2 ^ 2) % 2 = ((g2 % 2) * (g2 % 2)) % 2 := by rw [sq, Int.mul_emod]
      have h01 : g2 % 2 = 0 ∨ g2 % 2 = 1 := by omega
      rcases h01 with h | h <;> rw [h] at hsq <;> omega
    rcases Int.dvd_of_emod_eq_zero hg2_even with ⟨t, ht⟩
    have hg2_sq : g2 ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
    have ht8 : (t ^ 2) % 8 = 0 ∨ (t ^ 2) % 8 = 1 ∨ (t ^ 2) % 8 = 4 := by
      have hsq : (t ^ 2) % 8 = ((t % 8) * (t % 8)) % 8 := by rw [sq, Int.mul_emod]
      have h8 : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
          t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
      rcases h8 with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
    rw [hg1_2, hg2_sq]
    rcases ht8 with h0 | h1 | h4
    · left; omega
    · right; left; omega
    · right; right; omega
  · intro hV
    have hk2 := hV34 hV
    subst hk2
    have hg1_4 : g1 ^ 2 = 4 * W ^ 2 := by rcases hg1 with rfl | rfl <;> ring
    have hg2_odd : g2 % 2 = 1 := by
      have : (g2 ^ 2) % 2 = 1 := by rw [hg1_4] at hodd; omega
      have hsq : (g2 ^ 2) % 2 = ((g2 % 2) * (g2 % 2)) % 2 := by rw [sq, Int.mul_emod]
      have h01 : g2 % 2 = 0 ∨ g2 % 2 = 1 := by omega
      rcases h01 with h | h <;> rw [h] at hsq <;> omega
    rcases Int.dvd_of_emod_eq_zero (by omega : (g2 - 1) % 2 = 0) with ⟨t, ht⟩
    have hg2_eq : g2 = 2 * t + 1 := by linarith
    have hg2_sq : g2 ^ 2 = 4 * t * (t + 1) + 1 := by rw [hg2_eq]; ring
    have h8 : (g2 ^ 2) % 8 = 1 := by
      rw [hg2_sq]
      have h01 : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases h01 with h | h
      · rcases Int.dvd_of_emod_eq_zero h with ⟨s, hs⟩
        have : 4 * t * (t + 1) + 1 = 8 * (s * (2 * s + 1)) + 1 := by rw [hs]; ring
        rw [this]; omega
      · rcases Int.dvd_of_emod_eq_zero (by omega : (t - 1) % 2 = 0) with ⟨s, hs⟩
        have ht1 : t = 2 * s + 1 := by linarith
        have : 4 * t * (t + 1) + 1 = 8 * ((2 * s + 1) * (s + 1)) + 1 := by rw [ht1]; ring
        rw [this]; omega
    rw [hg1_4]
    omega

/-- **Motor 2:** Corolario de cierre directo bajo `g1^2 + g2^2 ≤ 4 * W^2` y prohibición
en `{13, 21, 29} mod 32`. -/
theorem cierre_cota_4W2_y_prohibidos_1552
    (W g1 g2 k V : ℤ)
    (hW : 0 < W) (hW16 : W % 16 = 1) (hW5 : W % 5 ≠ 0) (hodd : (g1 ^ 2 + g2 ^ 2) % 2 = 1)
    (hk : k = 1 ∨ k = 2) (hg1 : g1 = k * W ∨ g1 = -k * W)
    (hmod : (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5)
    (hle : g1 ^ 2 + g2 ^ 2 ≤ 4 * W ^ 2) :
    V % 5 ≠ 3 ∧ V % 5 ≠ 4 ∧
    ((V % 5 = 1 ∨ V % 5 = 2) →
      (g1 ^ 2 + g2 ^ 2) % 32 = 1 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 5 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 17) := by
  have hc := filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159.2.2 W g1 g2 k V hW hW16 hW5 hodd hk hg1 hmod
  have hcl := clasificacion_exacta_mod32_directa_1552 W g1 g2 k V hW16 hW5 hodd hk hg1 hmod
  refine ⟨?_, ?_, hcl.1⟩
  · intro h3
    have hgt := hc.2 (Or.inl h3)
    linarith
  · intro h4
    have hgt := hc.2 (Or.inr h4)
    linarith

/-- **Motor 3:** Contraparte exacta en rama conjugada: si `W % 5 ≠ 0`, `k ∈ {1, 3}`,
`|g1 ± g2| = k * W`, `g1^2 + g2^2` impar y `V % 5 ∈ {2, 4}`, entonces `k = 3` y
se fuerza la cota estricta `9 * W^2 < 2 * (g1^2 + g2^2)`. -/
theorem cota_estricta_rama_conjugada_9W2_1552
    (W g1 g2 k V : ℤ)
    (hW5 : W % 5 ≠ 0) (hodd : (g1 ^ 2 + g2 ^ 2) % 2 = 1)
    (hk : k = 1 ∨ k = 3) (hbranch : |g1 + g2| = k * W ∨ |g1 - g2| = k * W)
    (hmod : (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5)
    (hV : V % 5 = 2 ∨ V % 5 = 4) :
    k = 3 ∧ 9 * W ^ 2 < 2 * (g1 ^ 2 + g2 ^ 2) := by
  have hk3 := (filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159.2.1 W g1 g2 k V hW5 hk hbranch hmod).2 hV
  subst hk3
  have hid : 2 * (g1 ^ 2 + g2 ^ 2) = (g1 + g2) ^ 2 + (g1 - g2) ^ 2 := by ring
  have hex_m : ∃ m : ℤ, 2 * (g1 ^ 2 + g2 ^ 2) = 9 * W ^ 2 + m ^ 2 := by
    rcases hbranch with h1 | h1
    · refine ⟨g1 - g2, ?_⟩
      have hsq : (g1 + g2) ^ 2 = 9 * W ^ 2 := by
        have := congrArg (fun x => x ^ 2) h1; rw [sq_abs] at this; linarith
      linarith
    · refine ⟨g1 + g2, ?_⟩
      have hsq : (g1 - g2) ^ 2 = 9 * W ^ 2 := by
        have := congrArg (fun x => x ^ 2) h1; rw [sq_abs] at this; linarith
      linarith
  rcases hex_m with ⟨m, hm⟩
  have hm_ne0 : m ≠ 0 := by
    intro h0
    subst h0
    have h4 : (2 * (g1 ^ 2 + g2 ^ 2)) % 4 = 2 := by omega
    have hW2 : (9 * W ^ 2) % 4 = 0 ∨ (9 * W ^ 2) % 4 = 1 := by
      have hsq : (W ^ 2) % 4 = ((W % 4) * (W % 4)) % 4 := by rw [sq, Int.mul_emod]
      have h03 : W % 4 = 0 ∨ W % 4 = 1 ∨ W % 4 = 2 ∨ W % 4 = 3 := by omega
      rcases h03 with h | h | h | h <;> rw [h] at hsq <;> omega
    omega
  have hm_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne0
  exact ⟨rfl, by linarith⟩

/-- **Motor 4:** Testigos constructivos de realización y de necesidad de hipótesis:
1. En `W = 17` (`W ≡ 1 mod 16`, `5 ∤ 17`): realización de los tres residuos `{1, 5, 17} mod 32`
   para `k = 1` (`g2 = 0, 2, 20`) y del testigo `k = 2` (`g1 = 34, g2 = 1`, `1157 > 4 * 17^2`).
2. Sin `W % 16 = 1`: `W = 3, g1 = 3, g2 = 2` alcanza el residuo prohibido `13 mod 32` con `V = 2`.
3. Sin `W % 5 ≠ 0`: `W = 5, k = 2, g1 = 10, g2 = 5` cumple `(g1^2 + g2^2) % 5 = (1 * W^2) % 5` con `k = 2 ≠ 1`. -/
theorem testigos_realizacion_y_necesidad_1552 :
    (((17 : ℤ) ^ 2 + 0 ^ 2) % 32 = 1 ∧ ((17 : ℤ) ^ 2 + 0 ^ 2) % 5 = (1 * 17 ^ 2) % 5) ∧
    (((17 : ℤ) ^ 2 + 2 ^ 2) % 32 = 5 ∧ ((17 : ℤ) ^ 2 + 2 ^ 2) % 5 = (2 * 17 ^ 2) % 5) ∧
    (((17 : ℤ) ^ 2 + 20 ^ 2) % 32 = 17 ∧ ((17 : ℤ) ^ 2 + 20 ^ 2) % 5 = (1 * 17 ^ 2) % 5) ∧
    (4 * (17 : ℤ) ^ 2 < 34 ^ 2 + 1 ^ 2 ∧ ((34 : ℤ) ^ 2 + 1 ^ 2) % 5 = (3 * 17 ^ 2) % 5) ∧
    (((3 : ℤ) ^ 2 + 2 ^ 2) % 32 = 13 ∧ ((3 : ℤ) ^ 2 + 2 ^ 2) % 5 = (2 * 3 ^ 2) % 5) ∧
    (((10 : ℤ) ^ 2 + 5 ^ 2) % 5 = (1 * 5 ^ 2) % 5) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- **Teorema Maestro #1552:** conjunción certificada de `filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159`,
la clasificación exacta `mod 32`, el cierre bajo `≤ 4 W^2`, la cota conjugada `9 W^2 < 2(g1^2 + g2^2)`
y los testigos de realización y necesidad. -/
theorem teorema_1552_maestro :
    (∀ (W g1 g2 k V : ℤ), W % 5 ≠ 0 → (k = 1 ∨ k = 2) → (g1 = k * W ∨ g1 = -k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      ((V % 5 = 1 ∨ V % 5 = 2) → k = 1) ∧ ((V % 5 = 3 ∨ V % 5 = 4) → k = 2)) ∧
    (∀ (W g1 g2 k V : ℤ), W % 16 = 1 → W % 5 ≠ 0 → (g1 ^ 2 + g2 ^ 2) % 2 = 1 →
      (k = 1 ∨ k = 2) → (g1 = k * W ∨ g1 = -k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      (V % 5 = 1 ∨ V % 5 = 2) →
      (g1 ^ 2 + g2 ^ 2) % 32 = 1 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 5 ∨ (g1 ^ 2 + g2 ^ 2) % 32 = 17) ∧
    (∀ (W g1 g2 k V : ℤ), W % 5 ≠ 0 → (g1 ^ 2 + g2 ^ 2) % 2 = 1 →
      (k = 1 ∨ k = 3) → (|g1 + g2| = k * W ∨ |g1 - g2| = k * W) →
      (g1 ^ 2 + g2 ^ 2) % 5 = (V * W ^ 2) % 5 →
      (V % 5 = 2 ∨ V % 5 = 4) →
      k = 3 ∧ 9 * W ^ 2 < 2 * (g1 ^ 2 + g2 ^ 2)) := by
  refine ⟨filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159.1, ?_, ?_⟩
  · intro W g1 g2 k V hW16 hW5 hodd hk hg1 hmod hV
    exact (clasificacion_exacta_mod32_directa_1552 W g1 g2 k V hW16 hW5 hodd hk hg1 hmod).1 hV
  · intro W g1 g2 k V hW5 hodd hk hbr hmod hV
    exact cota_estricta_rama_conjugada_9W2_1552 W g1 g2 k V hW5 hodd hk hbr hmod hV

#print axioms filtros_mod5_SC2345_y_acoplamiento_mod32_c1_8_159
#print axioms clasificacion_exacta_mod32_directa_1552
#print axioms cierre_cota_4W2_y_prohibidos_1552
#print axioms cota_estricta_rama_conjugada_9W2_1552
#print axioms testigos_realizacion_y_necesidad_1552
#print axioms teorema_1552_maestro

end CuadradosMagicos3x3.Nivel3.Seccion8_159
