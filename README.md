# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de preparación global de vértices y filas](docs/CHECKPOINT_2026_09_18_GLOBAL_PREPARATION_COST.md): código/configuración comprobados `f4ffa12f`, CI `35342254990` aprobada, diagnóstico incremental con **1086 trabajos** y **34 consultas explícitas de axiomas sin `sorryAx` ni axiomas propios**.

`prepareIndexedRowsTimed` construye la lista canónica de vértices, prepara todos los trabajos locales, genera/deduplica sus filas e indexa los destinos. `global_rows_certificate` reúne igualdad exacta de vértices y filas con la ruta anterior y una cota del contador de la misma ejecución. La lista de átomos se genera una vez y se comparte; las fuentes se recorren directamente, sin búsquedas repetidas de posición. Se compilan también nueve ejemplos, incluidos seis del constructor global sobre un CGS explícito.

**Frontera del resultado:** programa ya compilado, `Listing` y letra booleana. Las consultas a `Listing.moves` tienen un precio abstracto explícito; no se ha demostrado su coste de máquina ni la generación de `Listing` desde datos brutos. Se cobran los recorridos de las listas devueltas. Las cotas son conservadoras y conservan el universo completo de coaliciones; no se anuncia un constructor optimizado `O(qT)` ni tiempo físico certificado.

**Siguiente bloque:** construir propietarios y máscara Büchi y empaquetar las filas calculadas como `Adjacency`, conservando sus dimensiones y orden y cobrando las conversiones. Después conectar búsqueda inicial, solver y compilación en una sola ejecución, y simplificar/presentar la cota global. La salida actual sigue siendo listas: no ejecuta todavía el solver dentro de esta función compuesta. No repetir la corrección lógica ya cerrada.

## Cierres anteriores vigentes

[Preparación local de soportes y átomos](docs/CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md), código `aa384b72`, CI `35338848658`, 1076 trabajos y 41 consultas. El nuevo bloque supera su pendiente de preparación global bajo el contrato de entrada indicado; los generadores locales siguen siendo sus componentes.

[Generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md), código `f75b3c4a`, CI `35334577360`, **1066 trabajos** y 37 consultas. La antigua cifra 870 fue una errata corregida en ese checkpoint.

[Arena directa e indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md), código `5c704902`, CI `35331180857`, y [certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md), código `e7f1c451`, CI `35326922544`. Se conservan sus fronteras de coste. No se ha cerrado el coste total de todas las fases ni certificado el programa Python.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Los diagnósticos se conservan como artefactos privados durante siete días y el checkpoint identifica sus copias descargadas. Estos registros no sustituyen una actualización del MAIN de la tesis ni de su ZIP/PDF.

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la evolución histórica; sus pendientes deben leerse junto con las actualizaciones posteriores, no como una lista actual independiente.
