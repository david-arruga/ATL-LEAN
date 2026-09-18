# ATL-LEAN

Formalización Lean de la compilación ATL→ACG y del procedimiento de model checking sobre CGS.

## Punto de continuidad — 18/09/2026

Consultar primero [el cierre de preparación local de soportes y átomos](docs/CHECKPOINT_2026_09_18_LOCAL_PREPARATION_COST.md): código/configuración comprobados `aa384b72`, CI `35338848658` aprobada, diagnóstico incremental con 1076 trabajos y 41 consultas explícitas de axiomas sin `sorryAx` ni axiomas propios.

Ya se construyen e instrumentan **`programSupportList` y `atomCodeList`** desde el programa y las entradas indicadas. Los puentes prueban igualdad exacta de listas, incluido orden y multiplicidad. Dos funciones compuestas entregan los soportes y átomos calculados al constructor de filas anterior y suman ambos contadores. Las cotas cobran los recorridos y conservan precios abstractos para las consultas; no certifican el tiempo físico del backend.

La frontera sigue siendo un programa ya compilado, `Listing`, la letra y los datos fuente. **No está cerrado el constructor completo de la arena.** El siguiente bloque es completar la preparación global de vértices, fuentes y trabajos, con un contrato explícito para los movimientos y para compartir o regenerar el universo de átomos. Después quedan propietarios, máscara Büchi, empaquetado y composición total con indexación y solver. No repetir la corrección lógica.

Sigue vigente [el cierre de generación de filas e indexación](docs/CHECKPOINT_2026_09_18_STRUCTURAL_ROWS_COST.md): código `f75b3c4a`, CI `35334577360`, **1066 trabajos** y 37 consultas de axiomas. La cifra 870 del resumen anterior era una errata de transcripción y queda expresamente corregida. Su resultado no cambia; el bloque nuevo supera parte de su pendiente de preparar las entradas locales.

También permanecen [la arena directa y su indexación](docs/CHECKPOINT_2026_09_18_DIRECT_INDEX_COST.md), código `5c704902`, CI `35331180857`, y [el certificado de decisión y coste del solver](docs/CHECKPOINT_2026_09_18_TIMED_CERTIFICATE.md), código `e7f1c451`, CI `35326922544`. Se conservan sus respectivas fronteras de coste; no se ha cerrado el coste total de todas las fases ni certificado el programa Python.

La rama de desarrollo es `codex/lean-baseline`; `main` no se ha actualizado. Los diagnósticos de CI se conservan como artefactos privados durante siete días y el checkpoint identifica su ejecución y copia descargada. Estos registros de Lean no sustituyen una actualización del MAIN de la tesis ni de su ZIP.

## Registros anteriores

[Estado de corrección extremo a extremo](docs/END_TO_END_CORRECTNESS_STATUS.md) conserva el cierre lógico anterior. [Registro de formalización](docs/FORMALIZATION_STATUS.md) conserva la evolución histórica; sus pendientes deben leerse junto con las actualizaciones posteriores, no como una lista actual independiente.
