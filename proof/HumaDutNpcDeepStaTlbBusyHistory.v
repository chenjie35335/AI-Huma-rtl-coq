From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutMatchPipeEdge HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoEdge HumaDutStqFastTypeAmoCompact
 HumaDutStqFastTypeAmoIssue.

From Huma Require Import HumaDutStqFastTypeQBWidthGate.

From Huma Require Import HumaDutStqFastTypeQBWidthRow HumaDutStqStaStage HumaDutStq.
From Huma Require Import HumaDutNpcDeepStaTlbDispRow HumaDutStqFastTypeQBWidthHistory
 HumaDutStqFastTypeQBWidthUnique HumaDutStqFastTypeQBWidthOneHot HumaDutStqStaReg
 HumaDutMatchDiagTrace HumaDutStqWrite HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbDispSent
 HumaDutNpcDeepStaTlbDispHistory HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQBWidthOrigin
 HumaDutStqFastTypeQBPayload HumaDutCsrPathFlow HumaDutGprOrigin HumaDutGprOriginMatch HumaDutPc HumaDutBus.
Import Bus.
From Huma Require Import HumaDutNpcDeepStaTlbRsHistory HumaDutNpcDeepStaTlbRsSent
 HumaDutNpcDeepSrcFlow HumaDutCsrPathIqRs1.
From Huma Require Import HumaDutNpcDeepStaTlbRsNames HumaDutNpcDeepStaTlbRsRow HumaDutNpcDeepStaTlbBusyBus HumaDutNpcDeepStaTlbBusyEdge.
Module NpcDeepStaTlbBusyHistory.
Import StqFastTypeAmoSlots StqFastTypeQBWidthHistory NpcDeepStaTlbBusyBus NpcDeepStaTlbBusyEdge.
Definition renamed (s:nat->IFF) a b:= word (fst(s a)) (CsrPathIqRs1.ren b).
Lemma assigned init env s j i t b :
 DutTrace.legal init env s j -> (i<64)%nat -> wrote env s j i t b ->
 tag (fst(s j)) i=renamed s (S t) b.
Proof.
 intros L I X. pose proof X as [[U _] [K A]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [e D].
 destruct (proj1 (row _ I)) as [V F].
 pose proof (B165.slice _ _ _ 151 7 _ H V ltac:(lia) ltac:(lia) ltac:(lia) (NpcDeepStaTlbRsRow.old true i I)) as Y.
 change (StqWrite.cut (B165.val (fst(s j)) (current i)) 151 7=tag (fst(s j)) i) in Y.
 unfold renamed. rewrite <-Y,<- (proj1 (NpcDeepStaTlbRsNames.physical _ _ _ D K)).
 apply Z.bits_inj. intro r. unfold StqWrite.cut. rewrite !MatchDiagTrace.slice_bits by lia.
 destruct ((r<?0)||(7<=?r)) eqn:Pr;[reflexivity|].
 rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in Pr.
 replace (r+154) with (151+r+3) by lia. rewrite (Z.add_comm r 151).
 apply eq_true_iff_eq. exact (NpcDeepStaTlbRsHistory.resident true _ _ _ _ _ _ _ _ L I X Pr).
Qed.
Lemma reason init env s j i t b :
 DutTrace.legal init env s j -> (i<64)%nat -> wrote env s j i t b ->
 waiting (fst(s j)) i=false ->
 incoming (fst(s(S t))) i=false \/
 exists p,(S t<p<j)%nat /\ awakened (fst(s p)) (renamed s (S t) b)=true.
Proof.
 induction j as [|j IH]; intros L I X W;pose proof (earlier _ _ _ _ _ _ X) as [T U];[lia|].
 destruct (back _ _ _ _ _ _ X) as [[Y Z]|[Y [P [Z A]]]].
 - subst j. rewrite (NpcDeepStaTlbBusyEdge.edge _ _ _ _ _ L I U),Z in W. now left.
 - rewrite (NpcDeepStaTlbBusyEdge.edge _ _ _ _ _ L I P),Z in W.
   pose proof (DutEdge.previous _ _ _ _ L) as Lj. destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
   destruct (picked (fst(s j)) i) eqn:E.
   + right. exists j. split;[lia|]. rewrite (select _ _ _ H I),(assigned _ _ _ _ _ _ _ Lj I A) in E. exact E.
   + cbn [negb] in W. rewrite andb_true_r,orb_false_iff in W.
     destruct (IH Lj I A (proj1 W)) as [G|(p&V&D)];[now left|right;exists p;split;[lia|assumption]].
Qed.
End NpcDeepStaTlbBusyHistory.

