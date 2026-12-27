From Stdlib Require Import Arith Lia Bool.
From Huma Require Import HumaDutPipelineOrigin.
Module NpcDeepLdOrigin.
Section Trace.
Variables busy take:nat->bool.
Definition active k:=match k with O=>false | S p=>busy (S p) end.
Definition input (_:nat):=Some tt.
Fixpoint state k := match k with
| O=>None
| S p=> if active (S p) then (if take p then input p else state p) else None
end.
Lemma source j :
 (forall p,p<j -> busy (S p)=true -> take p=false -> active p=true) ->
 active j=true -> exists k, PipelineOrigin.window (fun t=>busy (S t)) take j k.
Proof.
 intros A B.
 assert (X:state j=Some tt).
 { induction j as [|j IH];[discriminate|].
   change (busy (S j)=true) in B. cbn [state active]. rewrite B.
   destruct (take j) eqn:T;[reflexivity|].
   exact (IH ltac:(intros;apply A;auto;lia) (A j ltac:(lia) B T)). }
 destruct (proj1 (PipelineOrigin.exact_source (fun t=>busy (S t)) take input state
   eq_refl (fun _=>eq_refl) j tt) X) as (k&W&_).
 exists k. exact W.
Qed.
End Trace.
End NpcDeepLdOrigin.
