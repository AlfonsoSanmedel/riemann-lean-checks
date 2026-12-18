# riemann-lean-checks

[![Verificar Lean](https://github.com/AlfonsoSanmedel/riemann-lean-checks/actions/workflows/verificar.yml/badge.svg)](https://github.com/AlfonsoSanmedel/riemann-lean-checks/actions/workflows/verificar.yml)

**Alfonso L.P. (Spain) using Claude** · versión 1.0 · 18 de diciembre de 2026

## Español

Verificaciones formales en **Lean 4 + Mathlib** asociadas a la serie «41 pasos hacia la hipótesis de Riemann» (77 checks).

**Qué contiene**

- `EnunciadoRH.lean`: el enunciado `RiemannHypothesis` de Mathlib es exactamente la hipótesis de Riemann clásica. Bajo RH, todo cero con 0 < Re s, s ≠ 1, está en Re s = 1/2.
- `RiemannCompleto.lean`: 45 teoremas.
  - Dos desigualdades reales demostradas en Lean: Fejér, 3 + 4cos θ + cos 2θ ≥ 0, y la ley del exceso √p ≤ p/(2m) + m/2.
  - Cotas racionales rigurosas de log 2, γ y e^γ.
  - Criterios equivalentes a RH comprobados hasta 10⁵: Robin, Lagarias y Nicolas.
  - RH en cuerpos finitos:
    - Hasse en las 16 308 curvas elípticas con 5 ≤ p < 60;
    - Weil en curvas de género 2 para p < 200;
    - modularidad de 11a1.
  - τ de Ramanujan (691 y Deligne) y la serie theta de Leech.
  - Kummer (528 pares) y von Staudt–Clausen.
  - Mertens, la carrera de Chebyshev (26 861) y los emirps.
  - Jacobi r₂ hasta 10⁵, Miller–Rabin hasta 10⁶ y una torre de tipo Iwasawa.

**Qué NO se afirma**

- Este repositorio **no demuestra la hipótesis de Riemann**. No contiene ningún teorema `: RiemannHypothesis`; RH aparece sólo como hipótesis.
- La demostración formal de RH es la de L. Alpöge (con Claude), publicada el 20-11-2026; aquí sólo se cita.
- Las comprobaciones numéricas son finitas. Las partes con `native_decide` confían además en el compilador de Lean.
- Los checks sobre ceros (Turing, Gram, alturas hasta 10¹⁶), Li, momentos y GUE no están formalizados: requieren aritmética de intervalos para ζ, que Mathlib no tiene.

**Reproducir**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
git clone https://github.com/AlfonsoSanmedel/riemann-lean-checks
cd riemann-lean-checks
lake exe cache get
lake env lean EnunciadoRH.lean
lake env lean RiemannCompleto.lean
```

Resultado esperado: ninguna línea `error`, y los axiomas que lista `#print axioms` son sólo `propext`, `Classical.choice`, `Quot.sound` y, en los checks numéricos, el auxiliar de `native_decide`.

## English

Kernel-checked **Lean 4 + Mathlib** verifications for the series "41 steps towards the Riemann Hypothesis".

**Contents**

- The Mathlib statement of RH is the classical one.
- Two real inequalities are proved in Lean (Fejér 3–4–1 and the Stepanov excess law).
- Rigorous rational bounds for γ and e^γ.
- Robin, Lagarias and Nicolas checked up to 10⁵.
- Hasse, Weil (genus 2) and modularity of 11a1.
- Ramanujan τ, Deligne and the Leech theta series.
- Kummer and von Staudt–Clausen.
- Mertens, the Chebyshev race, emirps, Jacobi, Miller–Rabin and an Iwasawa-type tower.

**Not claimed**

- This repository does **not** prove the Riemann Hypothesis. The formal proof is L. Alpöge's (with Claude, 20 Nov 2026), cited here only.
- All numerical checks are finite.

## Uso de IA / AI use

Código y textos preparados con la asistencia de Claude (Anthropic). Una IA no es autora.
Code and text prepared with assistance from Claude (Anthropic). An AI is not an author.

## Licencia / License

Apache-2.0.
