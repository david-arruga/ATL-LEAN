# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md): código/configuración comprobados `f75b3c4a`, ejecución CI `35334577360` aprobada, 870 trabajos de compilación y las 37 consultas explícitas de axiomas de los tres módulos nuevos sin `sorryAx`.

El nuevo certificado cubre **generar y deduplicar filas desde datos locales preparados, y después indexar sus destinos**. Las filas resultantes alimentan realmente al indexador y coinciden, incluido su orden, con la ruta directa anterior. El modelo cobra barridos y deduplicaciones; sus precios de igualdad y otras consultas siguen siendo abstractos, no una certificación del tiempo físico.

Todavía no se incluye preparar los datos locales (`programSupportList`, `atomCodeList`, movimientos y fuentes), enumerar la lista de vértices ni empaquetar propietarios, máscara Büchi e índices como entrada del solver. El siguiente bloque es instrumentar esa preparación, empezando por soportes y universo de átomos, no repetir la corrección lógica.

Sigue vigente [el cierre de la arena directa y su indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md): código `5c704902`, CI `35331180857` aprobada. La corrección de la ruta directa, las cotas de indexación y la búsqueda inicial permanecen sin cambios; su pendiente de generar filas queda parcialmente cubierto por el nuevo bloque.

También sigue vigente [el certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md): código `e7f1c451`, CI `35326922544` aprobada. Su coste comienza con la arena ya disponible. No se ha cerrado aún el coste total de todas las fases ni se ha certificado el programa Python.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Estos registros de Lean no sustituyen una actualización del MAIN de la tesis ni de su ZIP.

## Registros anteriores

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico anterior. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la evolución histórica; sus pendientes deben leerse junto con las actualizaciones posteriores, no como una lista actual independiente.
