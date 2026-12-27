From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutIssueHistory HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady
 HumaDutNpcDeepLdIqOcc.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqGrant
 HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine
 HumaDutWbRobRetained.
Import ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay WbRobRetained
 NpcDeepLdIqEdge.
From Huma Require Import HumaDutPipelineLoadAgField HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutBus HumaDutGprOpIqPacket HumaDutMatchExtract HumaDutStqWrite
 HumaDutReclaim HumaDutLoadCore HumaDutPc HumaDutPipelineLoadBusyIssue
 HumaDutPipelineLoadBusyEdge HumaDutPipelineLoadBusyBus HumaDutPipelineLoadBusyMask.
Module PipelineLoadBusyHistory.
Import Bus PipelineLoadBusyEdge PipelineLoadBusyBus NpcDeepLdIqHistory.
Lemma open_row d st i : observed d st -> (i<64)%nat -> pop st i=true -> waiting st i=false.
Proof.
 intros H I P. unfold pop in P. rewrite (NpcDeepLdIqPop.path _ _ H),!Z.lor_spec,!orb_true_iff in P.
 assert (U:forall l,(l<4)%nat -> Z.testbit (NpcDeepLdIqPop.term st l) (Z.of_nat i)=true -> waiting st i=false).
 { intros l L T. unfold NpcDeepLdIqPop.term in T. rewrite Z.land_spec in T.
   apply andb_prop in T as [X _]. rewrite <- Reclaim.extract in X by lia. apply Z.eqb_eq in X.
   exact (PipelineLoadBusyIssue.issued _ _ l i H L I X). }
 destruct P as [[[A|A]|A]|A];[apply (U 3%nat)|apply (U 2%nat)|apply (U 1%nat)|apply (U O)];auto;lia.
Qed.
Definition dispatched (s:nat->IFF) t l:=StqWrite.cut (word (fst(s(S t))) (NpcDeepLdIqLayout.port l)) 154 7.
Lemma history init env s t l j i :
 DutTrace.legal init env s j -> (l<6)%nat -> PipelineIssue.bound 64 active s t j i ->
 pick (fst(s(S t))) 1 (put i l)=1 ->
 (forall u,(S t<=u<j)%nat -> PipelineOccupancy.running env s u) ->
 tag (fst(s j)) i=dispatched s t l /\
 (waiting (fst(s j)) i=false ->
 incoming (fst(s(S t))) i=false \/ exists p,(S t<p<j)%nat /\ awakened (fst(s p)) (dispatched s t l)=true).
Proof.
 induction j as [|j IH];intros L B [K [I R]] X P;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as T.
 destruct (Frame.at_edge _ _ _ _ T) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e Y].
 pose proof (P j ltac:(lia)) as [Power [_ Run]].
 pose proof (PipelineLoadAgField.step _ _ _ _ _ L I Run PipelineLoadAgField.Rs) as A.
 cbn [PipelineLoadAgField.start PipelineLoadAgField.width] in A.
 destruct (NpcDeepLdIqLayout.fields _ I) as [G W].
 unfold held in A.
 rewrite (MatchExtract.full _ _ _ 151 7 _ Y G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia)
    (PipelineLoadAgField.position i PipelineLoadAgField.Rs)
    (proj1 (PhysicalPc.get _ _ Y _ _ _ _ (PipelineLoadBusyBus.width _ I)))) in A.
 change (word (fst(s(S j))) (id (PipelineLoadAgField.location i PipelineLoadAgField.Rs))) with (tag (fst(s(S j))) i) in A.
 pose proof (edge _ _ _ _ _ L I Power) as E. cbv zeta in E,A.
 destruct (Nat.eq_dec j (S t)) as [J|J].
 - subst j. pose proof (NpcDeepLdIqOrder.selected _ _ H _ _ I B X) as O.
   pose proof (NpcDeepLdIqActive.fire _ _ _ _ H I O) as F.
   rewrite F in E,A. split;[|intros Z;left;congruence].
   unfold fresh in A. rewrite (NpcDeepLdIqWrite.write _ _ _ _ H I O),GprOpIqPacket.high in A by lia. exact A.
 - destruct (IH T B ltac:(split;[lia|split;[exact I|intros;apply R;lia]]) X ltac:(intros;apply P;lia)) as [Tag Reason].
   rewrite (R j ltac:(lia)) in A,E.
   split.
   + unfold held in A. rewrite (MatchExtract.full _ _ _ 151 7 _ H G ltac:(lia) ltac:(lia) ltac:(rewrite W;lia)
      (PipelineLoadAgField.position i PipelineLoadAgField.Rs)
      (proj1 (PhysicalPc.get _ _ H _ _ _ _ (PipelineLoadBusyBus.width _ I)))) in A. exact (eq_trans A Tag).
   + rewrite E. destruct (picked (fst(s j)) i) eqn:D.
     * intro. right. exists j. split;[lia|]. rewrite (select _ _ _ H I),Tag in D. exact D.
     * cbn [negb]. rewrite andb_true_r,orb_false_iff. intros [U _].
       destruct (Reason U) as [Z|(p&V&Z)];[left;exact Z|right;exists p;split;[lia|exact Z]].
Qed.
End PipelineLoadBusyHistory.
