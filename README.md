# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de la entrada completa del solver](docs/CHECKPOINT_2026_09_18_PACKED_ARENA_COST.md): código/configuración comprobados `00cabef7`, CI `35347362613` aprobada, diagnóstico incremental con **1094 trabajos** y **40 consultas explícitas de axiomas sin `sorryAx` ni axiomas propios/nativos**.

`ACGFinitePackedArena.prepareArenaTimed` construye vértices y filas, calcula propietarios y aceptación Büchi, convierte los índices a `Fin`, crea los vectores y devuelve una **`Adjacency` y su máscara Büchi con dimensión calculada**. Consume las listas realmente generadas y mide la dimensión sin volver a enumerar la arena. `packed_arena_certificate` prueba igualdad del paquete completo con la entrada directa anterior y una cota del contador de la misma ejecución.

La cota añade a `globalRowsBudget` el término `17 + (32 + 4*r)*n + 3*m`, con `r=p.store.next`, `n=ArenaSize` y `m=edgeCount`. Incluye la búsqueda del nodo para Büchi, la medida de longitud y los recorridos de conversión. Los precios de consultas y push de arrays siguen siendo un **modelo abstracto**, no tiempo físico, complejidad en bits ni garantía del asignador.

Se compilaron diez comprobaciones concretas, incluidas dos decisiones del solver sobre la entrada recién empaquetada; ambas tienen consultas explícitas de axiomas y se verifican con `decide +kernel`. No son un certificado general del coste de toda la ejecución ni una certificación de Python.

**Frontera:** programa ya compilado, `Listing` y letra booleana. Generar/leer `Listing` y justificar costes de máquina de sus consultas siguen fuera del contrato. La construcción completa de la entrada del solver queda cerrada bajo esa frontera; no se ha cerrado todavía todo el model checker instrumentado.

**Siguiente bloque:** compartir la preparación global entre empaquetado y búsqueda inicial, ejecutar el solver sobre ese mismo paquete y sumar los contadores. Después conectar la compilación del programa y simplificar/presentar el presupuesto total. No reconstruir los vértices para recuperar el índice inicial ni repetir la corrección lógica ya demostrada.

## Cierres anteriores vigentes

[Preparación global de vértices y filas](docs/CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md), código `f4ffa12f`, CI `35342254990`, 1086 trabajos y 34 consultas. Sus pendientes de propietarios/Büchi/empaquetado quedan superados por el nuevo bloque.

[Preparación local de soportes y átomos](docs/CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md), código `aa384b72`, CI `35338848658`, 1076 trabajos y 41 consultas; y [generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md), código `f75b3c4a`, CI `35334577360`, 1066 trabajos y 37 consultas. La antigua cifra 870 fue una errata corregida en ese checkpoint.

[Arena directa e indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md), código `5c704902`, CI `35331180857`, y [certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md), código `e7f1c451`, CI `35326922544`. Sus fronteras de coste se conservan; no equivalen por sí solas a la composición completa pendiente.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Los diagnósticos son artefactos privados con siete días de retención y el checkpoint identifica las copias descargadas. Estos registros no sustituyen una actualización del MAIN ni del ZIP/PDF de la tesis. Python y LaTeX no se modificaron en este bloque.

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la evolución histórica; sus pendientes deben leerse junto con las actualizaciones posteriores, no como una lista actual independiente.
