From Coq Require Import Lia ZArith.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutEdge HumaDutFrontRetired HumaDutPriority
 HumaDutSlots HumaDutNpcDeepJalRecRetained HumaDutNpcDeepRecord HumaDutNpcDeepStable HumaDutMatchFtqRead
 HumaDutNpcDeepRob HumaDutNpcDeepVector HumaDutNpcDeepJointNext HumaDutNpcDeepQueue HumaDutNpcDeepRelay
 HumaDutNpcDeepDecision HumaDutStqFastTypeLink HumaDutSeqCompare HumaDutSeqTotal HumaDutPclenSharedNext
 HumaDutGprOriginMatch HumaDutSharedIssue HumaDutStqWrite HumaDutNpc.
Import Frame NpcDeepDecision NpcDeepRelay NpcDeepRob.
Local Open Scope Z_scope.
Module NpcDeepJalRecOperands.
Definition route env snapshots j i k l st :=
 let issued:=fst (snapshots k) in let x0:=NpcDeepQueue.decoded env snapshots j i in
 let z:=packet snapshots j i in let ty:=StqFastTypeLink.kind z in
 if ty=?4 then
   let f:=StqWrite.cut z 97 3 in
   test f (x issued l) (y issued l)=test f (SeqCompare.a st) (SeqCompare.b st) /\
   (SeqTotal.redirect st x0=false -> PclenSharedNext.fallback env snapshots j i)
 else if ty=?2 then x issued l=SeqCompare.a st else True.
Theorem unchanged init env s j k l : DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in let old:=fst (s j) in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
 SharedIssue.recovery env s j -> FrontRetired.window env s j i ->
 NpcDeepRecord.source s j old i (S k) l ->
 NpcDeepStable.retained s k j (MatchFtqRead.ftq old i).
Proof.
 intros L i old E C H W D.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 destruct (NpcDeepRob.decoded _ _ _ _ _ L I E C) as (Y&_&V&_).
 rewrite Y in V. unfold NpcDeepVector.legal in V.
 assert (NZ:GprOriginMatch.insn (packet s j i)<>0).
 { intro Z. rewrite Z in V. cbn in V. lia. }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.event _ _ _ _ L E NZ H W) as A.
 refine (NpcDeepJalRecRetained.retained _ _ _ _ _ _ _ P I _
   (FrontRetired.protected _ _ _ _ _ P A) D).
 intro Z. apply NZ. unfold packet. rewrite Z. reflexivity.
Qed.
Theorem linked init env s j k l : DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in let old:=fst (s j) in let st:=fst (s (S j)) in
 Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
 SharedIssue.recovery env s j -> FrontRetired.window env s j i ->
 NpcDeepRecord.source s j old i (S k) l ->
 route env s j i k l st -> NpcDeepJointNext.route env s j i k l st.
Proof.
 intros L i old st E C H W D R.
 pose proof (unchanged _ _ _ _ _ _ L E C H W D) as U.
 unfold NpcDeepJointNext.route,route in *. cbv zeta.
 destruct (StqFastTypeLink.kind (packet s j i)=?4);[exact (conj U R)|].
 destruct (StqFastTypeLink.kind (packet s j i)=?2);[exact R|exact U].
Qed.
End NpcDeepJalRecOperands.
