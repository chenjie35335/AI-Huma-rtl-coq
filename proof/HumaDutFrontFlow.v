From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
Module FrontFlow.
Import MatchDecodeBus MatchFront.
Lemma full d st : observed d st -> FrontCount.size st=8 -> PhysicalGuard.read d st 173304 true.
Proof.
 intros H E. destruct (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto)) as [X A].
 unfold FrontCount.size in E. rewrite E in A.
 apply (compute _ _ H 173304 1 15 107 (VExprBinOp VBinGe (node 268327) (RV.lit 4 8)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A. reflexivity.
Qed.
Lemma blocked d st : observed d st -> FrontCount.size st=8 -> flag st 158759=false.
Proof.
 intros H F. pose proof (RobGrant.logical_not _ _ H 158757 64 57 173304 _ ltac:(vm_compute;reflexivity) (full _ _ H F)) as N.
 pose proof (CsrIrq.land _ _ H 158758 115 237 158756 158757 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 158756 110 129 ltac:(vm_compute;auto)) N) as B.
 pose proof (CsrIrq.land _ _ H 158759 119 269 158758 158765 _ _ ltac:(vm_compute;reflexivity)
  B (tap_bit _ _ H 158765 57 318 ltac:(vm_compute;auto))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C). destruct (flag st 158756);reflexivity.
Qed.
Lemma split_send d st : observed d st ->
 flag st 158769=(MatchHold.ready st && (FrontCount.size st=?0) && flag st 158759) /\
 FrontCount.push st=(flag st 158759 && negb (flag st 158769)).
Proof.
 intro H.
 pose proof (CsrIrq.land _ _ H 158768 96 130 158741 173303 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158741 57 316 ltac:(vm_compute;auto)) (FrontCount.empty _ _ H)) as P.
 pose proof (CsrIrq.land _ _ H 158769 122 240 158768 158759 _ _ ltac:(vm_compute;reflexivity)
   P (tap_bit _ _ H 158759 119 269 ltac:(vm_compute;auto))) as D.
 pose proof (RobGrant.logical_not _ _ H 158770 124 291 158769 _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158769 122 240 ltac:(vm_compute;auto))) as N.
 pose proof (CsrIrq.land _ _ H 158771 129 826 158759 158770 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158759 119 269 ltac:(vm_compute;auto)) N) as F.
 exact (conj (ReadRoute.bit_value _ _ _ _ D) (ReadRoute.bit_value _ _ _ _ F)).
Qed.
Lemma transfer d st : observed d st ->
 IqCount.take st=flag st 158759 /\
 (IqCount.take st=true <-> (flag st 158769=true /\ FrontCount.push st=false) \/
                             (flag st 158769=false /\ FrontCount.push st=true)).
Proof.
 intro H. destruct (split_send _ _ H) as [D F].
 pose proof (RobGrant.logical_not _ _ H 158753 58 143 160396 _ ltac:(vm_compute;reflexivity)
  (IqCount.empty _ _ H)) as E.
 pose proof (RobGrant.logical_not _ _ H 158765 57 318 158743 _ ltac:(vm_compute;reflexivity)
  (IqCount.clearing _ _ H)) as N.
 pose proof (CsrIrq.land _ _ H 158756 110 129 158753 158755 _ _ ltac:(vm_compute;reflexivity)
   E (tap_bit _ _ H 158755 105 631 ltac:(vm_compute;auto))) as A.
 pose proof (CsrIrq.land _ _ H 158758 115 237 158756 158757 _ _ ltac:(vm_compute;reflexivity)
   A (tap_bit _ _ H 158757 64 57 ltac:(vm_compute;auto))) as B.
 pose proof (CsrIrq.land _ _ H 158759 119 269 158758 158765 _ _ ltac:(vm_compute;reflexivity) B N) as C.
 assert (T:IqCount.take st=flag st 158759).
 { unfold IqCount.take. rewrite (ReadRoute.bit_value _ _ _ _ C).
   destruct (IqCount.size st=?0), (IqCount.clear st);cbn;now rewrite ?andb_false_r,?andb_true_r. }
 rewrite T,F,D. split;[reflexivity|].
 destruct (MatchHold.ready st && _), (flag st 158759);cbn;intuition discriminate.
Qed.
Theorem capacity init env s j : DutTrace.legal init env s (S j) ->
 0<=FrontCount.size (cycle s (S j))<=8.
Proof.
 induction j as [|j IH];intro L;unfold cycle;
 rewrite (proj1 (FrontCountEdge.transition _ _ _ _ L)).
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). lia.
 - destruct (powered _);[|lia].
   pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
   unfold cycle in IH. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   set (st:=fst (s (S j))) in *.
   assert (A:FrontCount.size st=8 -> FrontCount.push st=false).
   { intro E. rewrite (proj2 (split_send _ _ H)),(blocked _ _ H E). reflexivity. }
   assert (B:FrontCount.take st=true -> FrontCount.clear st=false /\ FrontCount.size st<>0).
   { unfold FrontCount.take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. tauto. }
   unfold FrontCount.count. destruct (FrontCount.clear st), (FrontCount.push st), (FrontCount.take st);
     cbn [Z.b2z] in *;rewrite Z.mod_small;intuition lia.
Qed.
End FrontFlow.
