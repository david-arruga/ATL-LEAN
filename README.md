# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Continuidad documental — 19/09/2026

Consultar [la entrega de tesis v0.30](docs/CHECKPOINT_2026_09_19_THESIS_V030.md): MAIN realmente actualizado y PDF completo de **136 páginas**, compilado con pdflatex/Biber desde una carpeta sin auxiliares anteriores. Se entregan fuente, PDF, recursos, originales, diffs, versión y logs como archivos de la conversación; **el MAIN y el PDF no están subidos a este repositorio**. El checkpoint guarda sus hashes y alcance, no inventa una URL permanente para descargarlos.

El capítulo 5 documenta la decisión Lean y su cota explícita; el capítulo 6 distingue la evidencia Python versionada de la evaluación histórica no reproducida. La portada, resumen, implementación, conclusión y registros están sincronizados. No se recompiló Lean ni se ejecutaron tests o experimentos Python en este bloque editorial. Los algoritmos y los cierres técnicos siguientes permanecen intactos.

**Siguiente frente:** evaluación reproducible del Python indexado a versión fijada, con oráculos, semillas, datos brutos y costes de fases separados, seguida de actualización documental con los resultados efectivamente obtenidos. No confundir el PDF íntegro con la reproducción de los experimentos históricos. Las ramas `main` permanecen sin cambios.

## Cierre técnico — 18/09/2026

Consultar [la cota explícita de entrada y su crecimiento](docs/CHECKPOINT_2026_09_18_EXPLICIT_POLYNOMIAL_COST.md): código/configuración comprobados `1aa6f31b`, CI `35389925770` aprobada, diagnóstico incremental con **1106 trabajos** y **24 consultas explícitas de axiomas sin `sorryAx` ni axiomas propios/nativos**.

**Punto de entrada ejecutable, sin cambios:** `ACGFiniteInputDecision.decideInputTimed`. Compila el programa, construye y empaqueta la arena, localiza el inicio y ejecuta el solver compartiendo los resultados calculados. Devuelve `Bool × Nat`. La corrección lógica y la composición instrumentada anteriores permanecen intactas; este bloque añade pruebas de cotas, no otro algoritmo.

**Cota explícita:** `ACGFiniteExplicitDecisionBound.input_polynomial_certificate` reúne la respuesta correcta y `contador ≤ F(N,T,2^g,s; precios)`, donde N es el tamaño de fórmula, T el volumen total de movimientos conjuntos, g el número de agentes y s el número de estados del CGS. `inputPolynomial` solo recibe esos tamaños y los precios: ya no necesita filas, vértices, soportes ni aristas generados como parámetros. El checkpoint da la expresión factorizada completa. La especialización a ATL abstracta conserva el puente lógico no computable de coaliciones; no lo confunde con la entrada codificada.

**Corolario con CGS y precios fijos:** `ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate` utiliza coeficientes naturales exactos para demostrar `contador ≤ F(1,T,2^g,s; precios)*N^3`. Es una cota superior conservadora del contador completo, no una cota inferior ni una afirmación de optimalidad. No sustituye la cota lineal de la fase de compilación ATL→ACG. Fijar solo los agentes no fija T y s; si varían los agentes, el factor `2^g` permanece explícito.

**Frontera:** Input codificado, Listing y letra booleana compatible con el etiquetado. El parser y construir/leer Listing desde datos brutos siguen fuera. Igualdades, conjuntos, consultas, transiciones y arrays conservan precios abstractos; no se certifican tiempo físico, costes en bits, memoria ni backend. La cota de esta implementación expandida no se atribuye sin prueba a la representación reducida de la memoria ni al programa Python.

El pendiente documental anunciado en este cierre técnico queda cubierto por la entrega v0.30 en el alcance descrito arriba. La reproducción de la evaluación continúa pendiente. Consultar ESTADO_DOCUMENTAL_RECUPERADO.md antes de interpretar el snapshot LaTeX y ESTADO_DOCUMENTAL_ACTUAL.md para la entrega nueva. No reabrir obligaciones históricas ya cerradas. Una cota más ajustada o una implementación con precios físicos necesita resultados adicionales, no está implícita.

## Cierres anteriores vigentes

[Decisión completa y coste compuesto](docs/CHECKPOINT_2026_09_18_FULL_DECISION_COST.md), código `5b5b569e`, CI `35384429590`, 1100 trabajos y 22 consultas. Su pendiente de simplificar la cota en parámetros de entrada queda cerrado por el nuevo bloque; sus garantías y su presupuesto más preciso no se sustituyen.

[Entrada completa del solver y empaquetado](docs/CHECKPOINT_2026_09_18_PACKED_ARENA_COST.md), código `00cabef7`, CI `35347362613`, 1094 trabajos y 40 consultas; y [preparación global de vértices y filas](docs/CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md), código `f4ffa12f`, CI `35342254990`, 1086 trabajos y 34 consultas.

[Preparación local de soportes y átomos](docs/CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md), código `aa384b72`, CI `35338848658`, 1076 trabajos y 41 consultas; y [generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md), código `f75b3c4a`, CI `35334577360`, 1066 trabajos y 37 consultas. La antigua cifra 870 fue una errata corregida en ese checkpoint.

[Arena directa e indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md), código `5c704902`, CI `35331180857`, y [certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md), código `e7f1c451`, CI `35326922544`, siguen siendo componentes del cierre actual.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Los diagnósticos privados tienen siete días de retención y los checkpoints identifican copias descargadas. El programa Python no queda certificado por estos teoremas. El estado de entrega MAIN/PDF se registra separadamente de las versiones de código.

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la historia; sus pendientes deben leerse junto con los cierres posteriores, no como una lista actual independiente.
