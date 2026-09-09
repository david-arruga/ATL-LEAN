# Estado de la formalización

## Referencia y alcance

La referencia matemática acordada es MAIN_REVISADO.tex, revisión v0.19,
incluida en TESIS_REVISION_v01.zip. El PDF antiguo no es la referencia de las
pruebas de soundness y completeness. Este registro no sustituye el LaTeX ni
afirma que toda la tesis esté formalizada.

El trabajo se mantiene en codex/lean-baseline; main se conserva.
Centraltheorem fue eliminado por el autor y no debe recuperarse.
Centraltheorem2 sigue siendo material previo pendiente de revisión.

## CGS.lean

Se conservan las definiciones de movimientos, decisiones conjuntas, CGS,
movimientos de coalición, resultados, estrategias sobre historias y
contramovimientos.

CGS.InThesisScope expresa finitud de proposiciones y agentes y no vacuidad
de agentes. No se exige finitud de estados. El estado inicial ya garantiza
que hay estados y num_moves_pos garantiza al menos un movimiento local.
Este predicado no se ha incorporado todavía a los teoremas globales:
habrá que exigir las hipótesis necesarias explícitamente.

Resultados demostrados:

- restrict_combine_left y restrict_combine_right: combinar movimientos y
  restringir recupera los movimientos originales.
- combine_restrictions: las dos restricciones reconstruyen una decisión.
- coalitionMove_has_extension: todo movimiento de coalición admite extensión.
- moveOutcome_iff_complement: equivalencia entre resultados y combinaciones
  con movimientos del complemento.
- moveOutcome_nonempty y successor_exists: existencia de resultados y sucesores.
- emptyCoalitionMove_unique, emptyCoalition_outcome_iff y
  fullCoalition_outcome_iff: casos extremos de coaliciones.
- goranko_van_drimmelen: dualidad de un paso, sustituyendo el sorry original.

defaultMove, defaultJointDecision y defaultCoalitionMove proporcionan
elecciones válidas mediante el movimiento local 1.

La dualidad trata un contramovimiento que responde a cada movimiento de A.
No identifica esa respuesta con una estrategia ordinaria independiente de
la coalición complementaria. La demostración usa lógica clásica y elección;
estos lemas no necesitan las hipótesis de finitud del ámbito de la tesis.

## Próximo bloque: ATL.lean

Reemplazar history_not_empty por una prueba y establecer el enlace entre el
último estado de pathHistory y el estado correspondiente del camino. Revisar
después semántica de estrategias y caminos antes de demostrar los
despliegues temporales.

Persisten axiomas en ATL.lean, entre ellos ag_unfold, au_unfold,
enforce_implies_cannot_avoid, neg_ag_unfold y neg_au_unfold.
La compilación conjunta no convierte esas suposiciones en teoremas.
Los otros módulos y el teorema central siguen pendientes de auditoría y
adaptación a la tesis revisada.

## Validación

Comprobación completa correcta en GitHub Actions:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34394313999

Commit comprobado: 056bc436942148d2f4b761ae6bc0a0581dcd04ca.
El código CGS fue introducido en b709dfcbafa916f9b5ad83c6c7915a7d8291c449.
lake build finalizó correctamente (146 trabajos), con todos los objetivos
del lakefile, incluido Centraltheorem2. Persisten advertencias de estilo.

Consultas #print axioms comprobadas en el registro:

- goranko_van_drimmelen: propext, choice, Quot.sound.
- moveOutcome_iff_complement: propext, choice, Quot.sound.
- fullCoalition_outcome_iff: Quot.sound.

Estas tres consultas no contienen sorryAx ni axiomas propios del proyecto.
CGS.lean ya no contiene pruebas sorry. Esto no certifica los axiomas o
enunciados del resto del repositorio.

La generación de documentación queda reservada a main en el workflow; las
ramas de revisión conservan la compilación y las comprobaciones de Lean.
