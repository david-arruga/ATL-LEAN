# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de la decisión completa y su coste compuesto](docs/CHECKPOINT_2026_09_18_FULL_DECISION_COST.md): código/configuración comprobados `5b5b569e`, CI `35384429590` aprobada, diagnóstico incremental con **1100 trabajos** y **22 consultas explícitas de axiomas sin `sorryAx` ni axiomas propios/nativos**.

**Punto de entrada:** `ACGFiniteInputDecision.decideInputTimed`. Recibe una fórmula `Input` con coaliciones booleanas, la representación finita `Listing`, la letra y los precios del modelo; devuelve `Bool × Nat`. Compila el `Program` una vez, construye y empaqueta la arena, busca el inicio en la misma lista generada y ejecuta el solver sobre ese paquete. `input_decision_certificate` reúne la equivalencia con la satisfacción ATL de la fórmula decodificada y la cota del contador de la misma llamada.

`atl_decision_certificate` da la especialización a la fórmula matemática original mediante el encoder lógico no computable `encodeCoal`. No se confunde ese puente con la entrada ejecutable ni se afirma un procedimiento para decidir predicados arbitrarios. La compilación nueva retiene el Program que consume esta ruta; no construye una tabla simbólica inutilizada ni compila dos veces. El compilador de tabla anterior permanece intacto.

**Coste compuesto:** `5*N + A + I0 + 600*(n*m) + 7`, desplegando los presupuestos, con A=`arenaBudget`, I0=`1+(k+3)*n` y N=`inputNodeCount`. A no es una constante: conserva los términos de construcción, coaliciones y duplicados. La composición de todas las fases queda cerrada, pero todavía hay que simplificar el presupuesto en tamaños explícitos de entrada. No se anuncia tiempo físico certificado ni una cota optimizada no demostrada.

**Frontera:** Input codificado, Listing y letra. Generar/leer Listing y el parser siguen fuera; los cargos de sus consultas y otras operaciones son abstractos. Los teoremas requieren la correspondencia de etiquetas de la interfaz anterior. Los ejemplos concretos comprueban true/false en el punto de entrada completo y un inicio de índice 2, no fijado a cero.

**Siguiente bloque:** simplificar `inputDecisionBudget` con las cotas ya verificadas de fórmula, CGS, aristas, coaliciones y movimientos, distinguiendo agentes fijos y variables. No rehacer la corrección lógica, la construcción o su composición ya cerradas. La actualización de la tesis y la evaluación Python permanecen como frentes distintos.

## Cierres anteriores vigentes

[Entrada completa del solver y empaquetado](docs/CHECKPOINT_2026_09_18_PACKED_ARENA_COST.md), código `00cabef7`, CI `35347362613`, 1094 trabajos y 40 consultas. Sus pendientes de búsqueda inicial, solver y enlace con compilación quedan superados por el nuevo bloque.

[Preparación global de vértices y filas](docs/CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md), código `f4ffa12f`, CI `35342254990`, 1086 trabajos y 34 consultas.

[Preparación local de soportes y átomos](docs/CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md), código `aa384b72`, CI `35338848658`, 1076 trabajos y 41 consultas; y [generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md), código `f75b3c4a`, CI `35334577360`, 1066 trabajos y 37 consultas. La antigua cifra 870 fue una errata corregida en ese checkpoint.

[Arena directa e indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md), código `5c704902`, CI `35331180857`, y [certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md), código `e7f1c451`, CI `35326922544`. Sus resultados parciales siguen siendo componentes del cierre actual.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Los diagnósticos privados tienen siete días de retención y el checkpoint identifica copias descargadas. Estos registros no sustituyen una actualización del MAIN ni del ZIP/PDF. Python y LaTeX no se modificaron en este bloque, y el programa Python no queda certificado por estos teoremas.

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la historia; sus pendientes deben leerse junto con los cierres posteriores, no como una lista actual independiente.
