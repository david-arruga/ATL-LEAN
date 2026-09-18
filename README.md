# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de la arena directa y su indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md): código/configuración comprobados `5c704902`, ejecución CI `35331180857` aprobada, 864 trabajos de compilación y las 30 consultas explícitas de axiomas sin `sorryAx`.

La ruta directa conserva la arena matemática y la decisión ATL. El nuevo coste instrumentado cubre **la indexación de filas ya preparadas y la búsqueda inicial**; no incluye todavía generar/deduplicar esas listas ni construir todo el objeto de entrada al solver. El siguiente bloque es instrumentar esa preparación, no repetir la corrección lógica.

Sigue vigente [el certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md): código compilado `e7f1c451`, CI `35326922544` aprobada. Su coste comienza con la arena ya disponible. Ninguno de estos cierres certifica el programa Python ni el tiempo físico del backend.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado.

## Registros anteriores

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico anterior. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la evolución histórica; sus pendientes deben leerse junto con las actualizaciones posteriores, no como una lista actual independiente.
