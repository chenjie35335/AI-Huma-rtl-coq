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
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute  HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount HumaDutPtabCountEdge HumaDutFrontFlow.
Module PtabFlow.
Import MatchDecodeBus MatchFront PtabCount.
Lemma synchronized d st : observed d st -> take st=IqCount.take st.
Proof.
 intro H.
 pose proof (RobGrant.logical_not _ _ H 158754 64 35 172932 _ ltac:(vm_compute;reflexivity)
   (PtabCount.empty _ _ H)) as X.
 pose proof (tap_bit _ _ H 168205 96 139 ltac:(vm_compute;auto)) as Y.
 pose proof (CsrIrq.lor _ _ H 158755 105 631 158754 168205 _ _ ltac:(vm_compute;reflexivity) X Y) as O.
 pose proof (CsrIrq.land _ _ H 158756 110 129 158753 158755 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158753 58 143 ltac:(vm_compute;auto)) O) as A.
 pose proof (CsrIrq.land _ _ H 158758 115 237 158756 158757 _ _ ltac:(vm_compute;reflexivity)
   A (tap_bit _ _ H 158757 64 57 ltac:(vm_compute;auto))) as B.
 pose proof (RobGrant.logical_not _ _ H 158765 57 318 158743 _ ltac:(vm_compute;reflexivity)
   (PtabCount.clearing _ _ H)) as N.
 pose proof (CsrIrq.land _ _ H 158759 119 269 158758 158765 _ _ ltac:(vm_compute;reflexivity) B N) as C.
 pose proof (CsrIrq.land _ _ H 158766 105 632 168205 158765 _ _ ltac:(vm_compute;reflexivity) Y N) as D.
 unfold take. rewrite (proj1 (FrontFlow.transfer _ _ H)), (ReadRoute.bit_value _ _ _ _ C),
    (ReadRoute.bit_value _ _ _ _ D).
 destruct (clear st), (size st=?0), (flag st 168205);cbn;rewrite ?andb_false_r,?andb_true_r;reflexivity.
Qed.
Fixpoint stored s j q :=
 match j with
 | O=>None
 | S k=>if push (cycle s k) && (q=?write_ptr (cycle s k)) then Some k else stored s k q
 end.
Definition filled s k q := exists t,(0<t)%nat /\ stored s k q=Some t.
Lemma permits st : take st=true -> clear st=false /\ (size st<>0 \/ push st=true).
Proof.
 unfold take,push. rewrite !andb_true_iff,orb_true_iff,!negb_true_iff,Z.eqb_neq. tauto.
Qed.
Theorem maintained init env s j : DutTrace.legal init env s (S j) ->
 let st:=cycle s (S j) in FifoHistory.valid 16 (filled s (S j)) (read_ptr st) (write_ptr st) (size st).
Proof.
 refine (FifoHistory.maintained 16 (DutTrace.legal init env s) (filled s)
   (fun k=>read_ptr (cycle s k)) (fun k=>write_ptr (cycle s k)) (fun k=>size (cycle s k))
   (fun k=>powered (env k)) (fun k=>clear (cycle s k)) (fun k=>push (cycle s k))
   (fun k=>take (cycle s k)) ltac:(lia) (DutEdge.previous init env s)
   (MatchPipeEdge.begin_reset init env s O) _ _ (PtabCountEdge.transition init env s) j).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H]. split;[|apply permits].
   exact (proj1 (proj1 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto)))).
 - intros k K _ q. unfold filled. cbn [stored].
   destruct (push _ && _) eqn:E;[intros;exists k;auto|].
   intros [D|[P ->]];[exact D|]. rewrite P,Z.eqb_refl in E. discriminate.
Qed.
Definition source s k := let st:=cycle s k in
 if size st=?0 then if push st then Some k else None else stored s k (read_ptr st).
Theorem head init env s j : DutTrace.legal init env s (S j) ->
 IqCount.take (cycle s (S j))=true -> exists t,(0<t)%nat /\ source s (S j)=Some t.
Proof.
 intros L T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite <- (synchronized d (cycle s (S j)) H) in T.
 unfold source. cbv zeta. destruct (size _ =? 0) eqn:E.
 - apply Z.eqb_eq in E. destruct (proj2 (permits _ T)) as [A|A];[contradiction|].
   rewrite A. exists (S j);split;[lia|reflexivity].
 - apply Z.eqb_neq in E.
   pose proof (proj1 (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto))) as N.
   change (0<=size (cycle s (S j))<32) in N.
   pose proof (proj2 (maintained _ _ _ _ L) 0 ltac:(lia)) as U.
   rewrite Z.add_0_r,Z.mod_small in U by exact (proj1 (PhysicalPc.get _ _ H 268363 4 871 1100 ltac:(vm_compute;auto))).
   exact U.
Qed.
End PtabFlow.
