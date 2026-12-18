/-
================================================================================
  EnunciadoRH.lean — el enunciado de la hipótesis de Riemann en Mathlib (check 45)
  Alfonso L.P. (Spain) using Claude.  Una IA no es autora: aquí es herramienta.

  QUÉ HACE: comprueba, con Lean y Mathlib, que la proposición `RiemannHypothesis`
  —la que demuestra la prueba formal de Alpöge–Claude (20-11-2026)— es exactamente la
  hipótesis de Riemann clásica, y repasa los hechos básicos de ζ que usa el enunciado.
  QUÉ NO HACE: no demuestra RH (esa prueba es una biblioteca aparte de 17 millones de
  líneas, ya verificada por las comunidades de Lean y Mathlib).

  Importa SÓLO el módulo de la zeta de Mathlib (no la biblioteca entera), para que
  quepa en un ordenador con poca memoria.

  CÓMO COMPILAR (Ubuntu/WSL):
      cd ~/verif
      lake exe cache get          (una vez; descarga Mathlib ya compilado)
      cp /mnt/c/Users/*/Downloads/EnunciadoRH.lean ~/verif/
      lake env lean EnunciadoRH.lean
  Saldrán unas líneas informativas (las de #check y #print axioms): eso es lo esperado.
  Lo que NO debe salir es la palabra «error».
================================================================================
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta

open Complex

namespace AlfonsoLP

/-! ## 1. El enunciado de Mathlib es el clásico

Mathlib define `RiemannHypothesis` como
`∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1/2`.
Las hipótesis anónimas son implicaciones; por eso la equivalencia es definicional. -/

theorem enunciado_RH_equivale :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  Iff.rfl

/-! ## 2. Los hechos de ζ que el enunciado necesita (lemas de Mathlib) -/

/-- Los ceros triviales −2, −4, −6, … que el enunciado excluye. -/
theorem ceros_triviales (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

/-- ζ(0) = −1/2. -/
theorem zeta_cero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-! ## 3. Una consecuencia, demostrada aquí

En la banda Re s > 0 los ceros triviales no aparecen (tienen parte real negativa); por
tanto, si RH es cierta, todo cero de ζ con Re s > 0 y s ≠ 1 está en la recta Re s = 1/2. -/

theorem RH_en_la_franja (h : RiemannHypothesis) (s : ℂ) (hz : riemannZeta s = 0)
    (hre : 0 < s.re) (h1 : s ≠ 1) : s.re = 1 / 2 := by
  apply h s hz _ h1
  rintro ⟨n, rfl⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp at hre
  linarith

/-! ## 4. Otros resultados de Mathlib sobre ζ (se muestran con #check) -/

-- ζ es derivable (holomorfa) fuera de s = 1.
#check @differentiableAt_riemannZeta
-- Para Re s > 1, ζ(s) es la serie de Dirichlet Σ 1/n^s.
#check @zeta_eq_tsum_one_div_nat_cpow
-- La ecuación funcional que relaciona ζ(1 − s) con ζ(s).
#check @riemannZeta_one_sub

/-! ## 5. De qué axiomas depende lo anterior

Deben salir sólo los tres axiomas estándar de Lean: propext, Classical.choice, Quot.sound
(o ninguno). Si apareciera `sorryAx`, algo no estaría demostrado. -/

#print axioms enunciado_RH_equivale
#print axioms RH_en_la_franja

end AlfonsoLP
