From Huma Require Import HumaDutPipeline HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutEdge HumaDutFrame.
Module PipelineDut.
Import MatchDecodeBus.
(* Decode is observed at the next edge. Rename is observed on its input bus. *)
Ltac start_stage j L k prev take :=
  let domain := type of L in
    let timeline := eval pattern j in domain in
    lazymatch timeline with
    | ?path _ =>
      lazymatch domain with
      | ?trace ?seed ?env ?s _ =>
        pattern j;
        lazymatch goal with |- ?G j =>
          refine (Pipeline.stage path G
            (fun t=>powered (env t)) (fun t=>take (fst(s t)))
            (fun _ H=>DutEdge.previous _ _ _ _ H)
            (fun H=>MatchPipeEdge.begin_reset _ _ _ _ H) _ j L)
        end; clear L j; intros k L prev
      end
    end.
Ltac cases_stage prev j hold reset_value :=
  lazymatch type of prev with
  | if ?p then _ else _ =>
    destruct p; [|solve [apply reset_value]];
    destruct prev as [j [-> hold]];
    lazymatch type of hold with ?take = false -> _ => destruct take end
  end.
Tactic Notation "pipeline_stage" ident(j) ident(L) ident(k) ident(prev) constr(take) :=
 start_stage j L k prev take.
Tactic Notation "pipeline_cases" ident(prev) ident(j) ident(hold) constr(z) :=
 cases_stage prev j hold z.
End PipelineDut.
