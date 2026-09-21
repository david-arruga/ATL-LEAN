# Continuidad — cota explícita y crecimiento en el tamaño de fórmula

## Versiones y resultado
Repositorio privado: `david-arruga/ATL-LEAN`; rama: `codex/lean-baseline`.
Base del bloque: `715e4fd5165af40a098e456de6f33487c2f5f24e`.
Código y configuración comprobados: `1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8`.
GitHub Actions: ejecución `35389925770`, trabajo `105745636607`, intento 1.
Resultado comprobado: `completed / success`. Lean y mathlib: versiones 4.33.1
fijadas por el repositorio. Finalización indicada por GitHub: 2026-09-18T20:17:05Z.

Se cierra el pendiente de sustituir los presupuestos dependientes del juego
generado por una cota explícita en tamaños de entrada y precios. También se
demuestra un corolario cúbico en el tamaño de fórmula cuando el CGS y los precios
del modelo se mantienen fijos. No se introduce ni se cambia un algoritmo.

## Cambios y conservación de resultados
Tres módulos nuevos, en la raíz y como objetivos explícitos de `lake build`:

| Archivo | Resultado | Consultas de axiomas |
|---|---|---:|
| ACGFiniteRowBudgetEnvelope.lean | Cota uniforme de filas y eliminación de la suma sobre trabajos generados. | 8 |
| ACGFiniteExplicitDecisionBound.lean | Polinomio cerrado en parámetros de entrada y certificado de la misma decisión. | 12 |
| ACGFiniteDecisionPolynomialGrowth.lean | Coeficientes exactos en N y cota cúbica con CGS/precios fijos. | 4 |

Solo se añaden estos módulos y se actualiza/reformatea `lakefile.toml`.
Todos los objetivos anteriores se conservan. Se eliminó un duplicado accidental
de ACGFiniteArena introducido durante el bloque antes de la revisión final.
No se modifica `decideInputTimed`, sus componentes, su semántica, sus
hipótesis ni la cota compuesta anterior. Los teoremas anteriores más precisos
siguen disponibles: la cota nueva es un corolario conservador, no su sustitución.

El cierre previo está en `CHECKPOINT_2026_09_18_FULL_DECISION_COST.md`.
Su pendiente de simplificar la cota en parámetros de entrada queda cerrado bajo
el mismo contrato. No se repiten soundness/completeness ni la auditoría completa.

## Parámetros de entrada y polinomio
Para la fórmula codificada f:
- N = `inputNodeCount f`.
- T = `moveVolume C E`, volumen total de movimientos conjuntos del CGS.
- c = `E.coalitions.length` = `2 ^ Fintype.card Agt`.
- s = `E.states.length` = `Fintype.card S`.
- k, prep, access y row son los precios abstractos existentes.

El teorema `inputDecisionBudget_le_polynomial` acota el presupuesto anterior,
no el contador de una ejecución distinta. `decideInputTimed_polynomial_bound`
lo compone con la cota del mismo `decideInputTimed`. El nuevo `inputPolynomial`
solo recibe esos números y precios: NO recibe un Program compilado, listas de
soportes o vértices, filas generadas, la etiqueta booleana ni una adyacencia.

Esta es una expresión factorizada exacta de ese polinomio. Definir:

```text
r = 2*N
q = 4*N
a = q*(1+2*c)
d = 2+a+T
H = q*c*T
n = 8*H+2
m = 19*H+2
L = (3*q+a+2*T*c*q)*s+2

B = 104+4*r+prep.flip+5*prep.letter+5*prep.resolve
        +2*prep.union+8*prep.subset

W = 29+(row.supportTest+row.outcome+36)*d
      +(row.stateEq+3)*d*d
      +(row.vertexEq+3)*(d+1)*(d+1)

V = 45+16*r+(10+19*c)*q
      +(25+(B+43)*q+7*a
         +2*(6+access.moveQuery+access.flipQuery+13*T)*c*q)*s
      +7*L+(access.vertexEq+3)*L*L

F(N,T,c,s; precios)
  = 5*N+31+V
      +(B+access.moveQuery+access.flipQuery+W+47+4*r+k)*n
      +7*m+(k+603)*n*m
```

`rowEnvelope_polynomial`, `vertexBudget_eq_polynomial` e
`inputPolynomial_expanded` verifican las identidades algebraicas correspondientes.
Aquí n y m son COTAS por tamaños de entrada, no mediciones de la arena generada.
L conserva la cota de longitud ANTES de la deduplicación global.

`canonical_rawSize_bound` utiliza el límite ya probado de dos soportes, el
tamaño del universo de átomos y el volumen de movimientos. `canonical_jobsBudget_bound`
sustituye la suma dependiente de trabajos por n veces una cota uniforme,
conservando el cargo del recorrido. No se cobra una deduplicación solo por los
elementos supervivientes ni se declara gratis un barrido global de átomos.

`input_polynomial_certificate` une respuesta correcta y contador <= F, con c y s
expresados por los cardinales. `atl_polynomial_certificate` especializa el resultado
a ATL abstracta mediante el puente no computable `encodeInput encodeCoal` ya
existente. La función ejecutable recibe coaliciones booleanas; no se afirma
decidibilidad computable de predicados Prop arbitrarios.

## Forma cúbica y agentes fijos/variables
`formulaCoefficients` define cuatro números naturales a0,a1,a2,a3 solo a partir
de T,c,s y precios. `inputPolynomial_coefficients` prueba la identidad EXACTA:

```text
F(N,T,c,s; precios) = a0+a1*N+a2*N^2+a3*N^3.
```

No es un ajuste estadístico a muestras. Los coeficientes no dependen de f,
de N, de una arena calculada o de sus resultados. Al ser naturales, para N>=1:

```text
F(N,T,c,s; precios) <= F(1,T,c,s; precios)*N^3.
```

`inputPolynomial_cubic_bound` verifica esa desigualdad.
`decideInputTimed_cubic_formula_bound` la aplica al contador completo usando
`inputNodeCount_pos`, sin añadir una hipótesis semántica. La forma conjunta
es `fixed_cgs_cubic_certificate`.

Con un CGS, su Listing y los precios fijados, K=F(1,T,2^g,s; precios) es
independiente de la fórmula. Esto justifica una cota SUPERIOR O(N^3) para el
contador en ese régimen, no una cota inferior cúbica ni una afirmación de optimalidad.
No cambia la cota lineal del compilador simbólico ATL->ACG, que es otra fase.

Fijar solo el número de agentes hace constante c=2^g, pero NO fija T ni s:
la cota general F conserva ambos parámetros. Si varía g, el factor 2^g permanece;
no se presenta F como un polinomio en g ni como una garantía para una entrada
CGS compacta que oculte el volumen de movimientos conjuntos.

Esta implementación expandida y su cota conservadora no se identifican con
la representación reducida de la memoria. Una comparación de complejidades debe
mantener las representaciones y los modelos de entrada separados.

## Alcance del coste
Se preserva el contrato Input + Listing + letra y el modelo abstracto de precios.
El parser, la generación/lectura de Listing desde datos brutos y las implementaciones
físicas de sus consultas siguen fuera del contrato.
Los precios de igualdad, conjuntos, transiciones, etiquetado y arrays NO son
cotas de máquina demostradas. Fijarlos en el corolario cúbico es fijar el modelo,
no demostrar que comparaciones de vértices de cualquier tamaño tengan tiempo
constante. No se certifican costes en bits, pila, memoria, asignación, GC ni backend.
Tampoco se certifica el programa Python de la tesis.

## Comprobaciones efectivamente ejecutadas
La primera integración de los dos módulos de cota general ya pasó en `b40af71d`,
ejecución `35389663352`, trabajo `105744792917`: diagnóstico incremental con
1105 trabajos y 20 consultas de axiomas. No incluía todavía el módulo de crecimiento.

La evidencia FINAL incluye los tres módulos y el objetivo nuevo. Artefacto privado
`lean-development-diagnostics`, ID `10565871801`, de la ejecución indicada arriba.
Se descargó y examinó el ZIP:

```text
commit.txt: 1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8
exit-code.txt: 0
lake-build.log: Build completed successfully (1106 jobs).
SHA-256 ZIP: ab2f16abbb7938e8f51f7897924d16ac9b4353dbc6f899e54095c168a598c130
```

El log conservado es el segundo `lake build` incremental; los módulos nuevos
aparecen como Replayed en ese registro. Se consultó por separado el éxito del
paso principal. No es una recompilación limpia de todas las dependencias.

Se verificaron las 24 consultas explícitas de axiomas (8+12+4), incluidas las
listas de dependencias partidas en varias líneas. Todas las dependencias están
contenidas en `propext`, `Classical.choice` y `Quot.sound`; no hay `sorryAx`,
axiomas propios ni axiomas de evaluación nativa en esas consultas.
No se introdujeron sorry ni axiomas para cerrar las obligaciones.

Hay dos ejemplos nuevos `by decide` que comprueban expresiones numéricas de
los presupuestos: F(1,1,2,1) con todos los precios 1 vale 6515918, y W(0) con
precios 1 vale 33. Esos números NO son costes medidos del solver.
No se ejecutaron nuevos experimentos del programa Python, ni se usa una muestra
para sustituir las pruebas universales.

Se usó SymPy localmente como comprobación auxiliar de las expansiones y Python
para inspeccionar el ZIP/log y extraer las dependencias. No son verificadores
independientes del kernel; la evidencia formal es la compilación Lean indicada.
No se ejecutaron `lake test`, `lake lint`, `mk_all-check`, `axiom-audit`,
verificadores externos ni compilación Lean local. Persisten advertencias de
estilo e instancias sin usar. Docgen se mantiene omitido.

## Continuidad, persistencia y siguiente paso
El código y la configuración están guardados en GitHub en el commit comprobado.
Este checkpoint y su enlace en README son documentación posterior con [skip ci],
no otra ejecución Lean. El diagnóstico tiene retención privada de siete días y
una copia descargada en esta conversación. El paquete de evidencia no es un
clon autónomo del repositorio ni un binario del programa.

La corrección lógica, la composición ejecutable instrumentada y su cota explícita
de entrada quedan cerradas bajo el contrato descrito. Una cota más ajustada o
precios de máquina requieren resultados adicionales, no están implícitos.

Siguiente frente: consolidar la entrega documental/evaluación con versiones
identificadas. Incorporar al MAIN la tabla de correspondencias y estos resultados,
separando demostración escrita, verificación Lean, evidencia experimental Python,
representación del juego y modelo de coste; después generar el PDF revisado.
Consultar primero ESTADO_DOCUMENTAL_RECUPERADO.md al interpretar el snapshot LaTeX.
No repetir auditorías completas ni reabrir obligaciones históricas superadas.

`main` conserva `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.
No se fusionó, borró historia ni publicó material privado. Python, MAIN_REVISADO.tex
y el ZIP de la tesis no se modificaron en este bloque. No se compiló LaTeX.
Esta nota de continuidad no sustituye una entrega del MAIN/PDF actualizado.

Fuentes primarias: módulos del commit 1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8 y ejecución
https://github.com/david-arruga/ATL-LEAN/actions/runs/35389925770 .
