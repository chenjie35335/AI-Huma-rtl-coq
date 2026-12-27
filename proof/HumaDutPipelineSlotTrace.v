From Stdlib Require Import Arith Lia.
From Huma Require Import HumaDutIssueHistory HumaDutPipeline.
Module PipelineSlotTrace.
(* Acceptance replaces old contents even on a simultaneous release.  Only
   strict intermediate edges must preserve the selected packet. *)
Section Slot.
Variables (legal:nat->Prop) (live accept:nat->bool)
          (run take held:nat->Prop) (payload:nat->nat->Prop).
Hypothesis prefix : forall j, legal (S j) -> legal j.
Definition update j :=
  0<j /\ run j /\
  ((accept j=true /\ take j /\ payload j (S j)) \/
   (accept j=false /\ live j=true /\ held j /\ (forall k, payload k j -> payload k (S j)))).
Hypothesis step : forall j, legal (S j) -> live (S j)=true -> update j.
Theorem trace j : legal j -> 0<j -> live j=true ->
 exists k, 0<k<j /\ take k /\ payload k j /\
   (forall q, k<=q<j -> run q) /\ (forall q, k<q<j -> held q).
Proof.
 intros L J V.
 assert (Boot:legal 1 -> ~update 0) by (intros _ [N _];lia).
 assert (Prev:forall p,legal (S p)->live (S p)=true ->
     update p /\ (accept p=true \/ live p=true)).
 { intros p U X. pose proof (step p U X) as D. split;[exact D|]. unfold update in D. tauto. }
 destruct (IssueHistory.latest legal live accept prefix update Boot Prev j L J V)
   as (t&T&B&A&R).
 destruct (R (S t) ltac:(lia)) as [_ [_ [[_ [F Y]]|[D _]]]];[|congruence].
 assert (Keep:forall q,S(S t)<=q<j -> held q /\ forall k,payload k q -> payload k (S q)).
 { intros q Q. destruct (R q ltac:(lia)) as [_ [_ [[D _]|[_ [_ H]]]]];[rewrite (B q Q) in D;discriminate|exact H]. }
 exists (S t). split;[lia|]. split;[exact F|]. split.
 - refine (Pipeline.stable (fun a b:Prop=>b->a) (fun _ h=>h)
     (fun _ _ _ f g h=>f (g h)) legal (payload (S t)) (fun q=>S(S t)<=q<j)
     prefix (fun q _ Q=>proj2 (Keep q Q) (S t)) _ j L T (fun _ Q=>Q) Y).
 - split;[intros q Q;exact (proj1 (proj2 (R q Q)))|intros q Q;exact (proj1 (Keep q Q))].
Qed.
End Slot.
End PipelineSlotTrace.
