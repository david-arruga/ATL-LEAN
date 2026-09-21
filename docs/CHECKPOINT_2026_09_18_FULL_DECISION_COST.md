# Continuidad — decisión completa desde Input y coste compuesto (18/09/2026)

## Versiones y resultado

Repositorio privado: `david-arruga/ATL-LEAN`; rama: `codex/lean-baseline`.
Base: `b730d08c67c666e4fe177cac00e1bc1e2d1dfe35`.
Código y configuración comprobados: `5b5b569e696520396b51e29471091a0a8438e5b4`.
GitHub Actions: ejecución `35384429590`, trabajo `105727874588`, intento 1.
Resultado consultado: `completed / success`, finalizado el 18/09/2026 a las
19:14:19 UTC. Pasaron el build principal y el diagnóstico incremental.
Se mantiene Lean 4.33.1 y las dependencias fijadas del repositorio.

Queda cerrada la COMPOSICIÓN EJECUTABLE INSTRUMENTADA desde una fórmula
`ATLExecutable.Input` con coaliciones booleanas hasta la decisión Bool,
incluyendo compilación del Program, construcción/empaquetado de la arena,
búsqueda inicial y solver. El certificado une corrección y cota del contador
de esa misma ejecución. La cota todavía es una composición de presupuestos:
simplificarla completamente en parámetros de entrada es el siguiente objetivo.
No es una certificación de tiempo físico ni del programa Python.

## Archivos y conservación de resultados

Tres módulos nuevos, en la raíz y como objetivos explícitos de `lake build`:

| Módulo | Contenido | Consultas de axiomas |
|---|---|---:|
| `ACGFiniteProgramDecision.lean` | Arena, búsqueda inicial compartida, solver y certificado desde Program. | 10 |
| `ACGFiniteInputDecision.lean` | Compilación con Program retenido y certificado desde Input/ATL. | 8 |
| `ACGFiniteInputDecisionRegression.lean` | Dos decisiones completas, índice inicial no nulo y cota concreta. | 4 |

La comparación base -> código comprobado solo añade esos tres archivos y
modifica `lakefile.toml`. No se modifica ningún módulo previo del compilador,
arena, indexador, empaquetado o solver; tampoco el workflow. La instrumentación
nueva es adicional. Se reutilizan, no se vuelven a demostrar, los resultados
semánticos de la cadena anterior.

Este cierre supera los pendientes de composición y enlace con la compilación
de `CHECKPOINT_2026_09_18_PACKED_ARENA_COST.md`. Sus teoremas y fronteras parciales
siguen vigentes. No se reabren pendientes de snapshots anteriores que ya fueron
cerrados posteriormente.

## Ejecución y garantías de valor

`pointKnownTimed` recibe las listas realmente calculadas: llama a `packKnownTimed`
y a `ListIndex.idxOfTimed` sobre la MISMA lista de vértices. La pertenencia del
inicio y las igualdades ya probadas justifican que el índice pertenece a la
propia dimensión calculada del paquete. `PointedInput` transporta la entrada
y ese índice Fin; no se usa cero por defecto ni una respuesta opcional.

`preparePointedTimed` ejecuta `prepareIndexedRowsTimed` una sola vez y comparte
sus listas con empaquetado y búsqueda. `solveInitialTimed` ejecuta
`Cost.solveMaskTimed` sobre ese paquete y lee su propio índice inicial.
`runProgramTimed` compone ambas etapas y suma los contadores.

`preparePointedTimed_value` identifica paquete e índice con la ruta canónica.
`runProgramTimed_value` identifica la respuesta con el bit inicial de la ruta
directa ya verificada. `runProgramTimed_iff_accepts` enlaza esa respuesta con
la aceptación del ACG del Program. La corrección lógica previa no se presenta
como un descubrimiento nuevo de este bloque.

El compilador instrumentado previo `ATLExecutable.compileTimed` devuelve una
tabla simbólica, NO el Program que necesita esta ruta. Para evitar compilar
dos veces se añade `compileInputProgramTimed`: reutiliza `normalizeTimed` y
`buildTimed`, conserva su Program calculado y deriva su buena formación de la
prueba anterior. Su valor es exactamente `compileInput f`.
No se construye una tabla simbólica que el procedimiento no consume; la emisión
y evaluación de transiciones locales se cobran donde ocurren, en la preparación
de la arena. La función anterior de tabla simbólica y su cota no se modifican.

`ACGFiniteInputDecision.decideInputTimed` consume ese Program calculado y devuelve
`Bool × Nat`. No recibe una arena, un índice o una región ganadora ya resueltos.
Sus argumentos ejecutables son Input, los precios del modelo, Listing y la letra,
además de las instancias/operaciones de la representación finita del CGS.

`input_decision_certificate` prueba para la MISMA llamada:

```text
respuesta = true <-> models C C.s0 (inputMeaning decodeCoal f)
contador <= inputDecisionBudget C f k prep access row E letter
```

La hipótesis hletter conserva la correspondencia del etiquetado booleano con
el matemático. Listing conserva el contrato previo de enumeración completa
sin duplicados; no se añaden hipótesis semánticas para cerrar las pruebas.

`atl_decision_certificate` especializa el resultado a la fórmula matemática
original mediante `encodeInput encodeCoal`. Ese encoder de coaliciones Prop
sigue siendo no computable: es una prueba de representabilidad, no un algoritmo
para decidir predicados arbitrarios. La función ejecutable trabaja con Input
cuyas coaliciones ya tienen código booleano.

## Costes y límites del modelo

Todos los contadores mantienen el modelo abstracto de registros, recorridos y
consultas de los bloques anteriores. Los presupuestos de cada etapa se suman
porque las funciones están efectivamente compuestas y comparten sus resultados,
no por atribuir un contador nuevo a otra ejecución de referencia.

Sea N = `inputNodeCount f`, p = `compileInput f`, n = `ArenaSize C p E letter`,
m = `edgeCount (adjacency C p E letter)`, A = `arenaBudget C p k prep access row E letter`
y I0 = `1 + (k+3)*n`. Los enunciados prueban:

```text
compileInputProgramTimed <= 4*N + 1 <= 5*N
preparePointedTimed      <= A + I0 + 4
runProgramTimed          <= pointedBudget + 600*(n*m) + 2
decideInputTimed         <= 5*N + programDecisionBudget + 1
```

Desplegando estos presupuestos, la última expresión es
`5*N + A + I0 + 600*(n*m) + 7`.
A ya incluye vértices, trabajos, filas, indexación, metadatos, dimensión y
empaquetado. I0 cobra la búsqueda sobre la lista generada. El solver opera
sobre ese mismo paquete y sus contadores previos. Las unidades constantes
adicionales corresponden a conexión, construcción de registros y lectura final.

No se afirma que A sea una constante ni que todo el procedimiento sea lineal
en la fórmula. A conserva los factores de coaliciones, volúmenes y duplicados;
`jobsBudget` y otros términos aún requieren simplificación para una presentación
final únicamente en tamaños de entrada y precios. Se conserva el universo
completo de coaliciones `2^|Agt|`, sin trasladar las constantes de la arena
reducida escrita a esta representación expandida.

Generar/leer Listing a partir de datos brutos y el parser permanecen fuera
del contrato. `moveQuery` y los precios de igualdad, conjuntos, etiquetado,
resultados y arrays son cargos abstractos, no cotas demostradas del tiempo de
máquina de cualquier implementación de esas operaciones. Tampoco se certifican
memoria, pila, costes en bits, asignación, GC ni el backend de Lean.

## Comprobaciones efectivas

Artefacto privado `lean-development-diagnostics`, ID `10562194734`, ejecución
`35384429590`; caducidad informada: 25/09/2026. ZIP descargado y examinado:

```text
commit.txt: 5b5b569e696520396b51e29471091a0a8438e5b4
exit-code.txt: 0
lake-build.log: Build completed successfully (1100 jobs).
SHA-256 ZIP: 8e3072b0160e6b00b3514e3c674bc1aa80cb6a9a35c51af8d4570a50dd3ca962
```

El log capturado procede del SEGUNDO build incremental. Los tres módulos
aparecen como Replayed; el éxito del paso principal se consultó por separado.
No es una reconstrucción limpia ni un benchmark. Se examinaron las 22 consultas
de axiomas, incluidas las listas multilínea: todas están contenidas en
`propext`, `Classical.choice` y `Quot.sound`. Ninguna tiene `sorryAx` ni axiomas
propios o de evaluación nativa. El script local verificó identidad de commit,
hash, salida, ausencia de errores y los conteos 10+8+4; también detectó
correctamente el diagnóstico fallido previo. Ese script procesa logs, no
verifica de nuevo el kernel ni ejecuta el programa Python de la tesis.

Se compilaron cinco comprobaciones concretas: dos costes de compilación con
`by decide`, y tres resultados con `decide +kernel`. `literal_true` y
`literal_false` ejecutan el NUEVO punto de entrada completo y obtienen true/false.
`next_initial_index` comprueba que el inicio del programa X p se busca y vale 2,
no 0. La letra false es una entrada estructural alternativa: no se presenta como
codificación del etiquetado True del CGS del ejemplo. `concrete_full_bound`
es además una especialización del teorema general, no evidencia por muestreo.

Se leyeron diagnósticos fallidos, entre ellos `35383564569` (sustitución de
longitud e igualdades de paquetes dependientes) y `35384061810` (nombre sin
calificar `inputSize`). Se corrigieron las pruebas y el nombre, sin cambiar
los algoritmos, debilitar enunciados, introducir sorry o añadir axiomas.
Las salidas provisionales con sorryAx en builds fallidos no cuentan como cierre.

No se ejecutaron `lake test`, `lake lint`, `mk_all-check`, la acción independiente
`axiom-audit`, verificadores externos ni compilación Lean local. Los builds fueron
en GitHub Actions. Persisten advertencias de estilo; docgen quedó omitido.

## Siguiente objetivo y persistencia

La composición completa del contador, incluida la compilación, ya NO es un
pendiente. El siguiente bloque es desplegar y simplificar `inputDecisionBudget`
en parámetros explícitos de fórmula/CGS y precios, reutilizando las cotas de
estados, aristas, coaliciones y movimientos existentes. Deben distinguirse las
especializaciones con agentes fijos y variables y compararse las representaciones
sin atribuir a esta ruta una cota optimizada no demostrada.

Después corresponde la consolidación de la entrega documental y de la evaluación
Python según sus versiones; ese frente no queda resuelto por estos teoremas.

Código y configuración están en GitHub en el commit comprobado. Este checkpoint
y el README son cambios documentales posteriores con [skip ci], no otra ejecución
Lean. Los diagnósticos tienen una copia descargada y un paquete de evidencia de
esta conversación; el paquete NO es un clon autónomo ni un binario del programa.
El script local de inspección no forma parte de los módulos Lean del repositorio.

`main` no se ha modificado respecto de `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.
No se fusionó ni se borró historia. Python, MAIN_REVISADO.tex y el ZIP de la tesis
no se modificaron; no hubo nuevos experimentos Python ni compilaciones LaTeX.
Una nota de continuidad no sustituye la futura entrega del MAIN/PDF actualizado.

Fuentes primarias: módulos del commit 5b5b569e696520396b51e29471091a0a8438e5b4 y
https://github.com/david-arruga/ATL-LEAN/actions/runs/35384429590 .
