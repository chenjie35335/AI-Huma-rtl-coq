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
Module IqOccupied.
Import IqCount MatchDecodeBus MatchFront.
Definition filled s j q := exists k,(0<k)%nat /\ WalkIqOrigin.producer s j q=Some k.
Definition valid s j :=
 let st:=cycle s j in
 write_ptr st=(read_ptr st+size st) mod 16 /\
 forall i,0<=i<size st -> filled s j ((read_ptr st+i) mod 16).
Lemma updated s j q : (0<j)%nat ->
 filled s j q \/ (push (cycle s j)=true /\ q=write_ptr (cycle s j)) ->
 filled s (S j) q.
Proof.
 intro J. unfold filled. cbn [WalkIqOrigin.producer]. change (WalkIqStep.writes (WalkIqOrigin.cycle s j) q) with
 (push (cycle s j) && (q=?write_ptr (cycle s j))).
 destruct (push _ && _) eqn:E;[intros;exists j;auto|].
 intros [D|[P ->]];[exact D|]. rewrite P,Z.eqb_refl in E. discriminate.
Qed.
Theorem maintained init env s j : DutTrace.legal init env s (S j) -> valid s (S j).
Proof.
 refine (FifoHistory.maintained 16 (DutTrace.legal init env s) (filled s)
   (fun k=>read_ptr (cycle s k)) (fun k=>write_ptr (cycle s k)) (fun k=>size (cycle s k))
   (fun k=>powered (env k)) (fun k=>clear (cycle s k)) (fun k=>push (cycle s k))
   (fun k=>take (cycle s k)) ltac:(lia) (DutEdge.previous init env s) _ _ _
   (IqCountEdge.transition init env s) j).
 - intros (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ Z] & _).
   unfold powered,flag,word. change (sfind 2 (env O)=value 1 0) in Z. rewrite Z. reflexivity.
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H]. split.
   + exact (proj1 (proj1 (PhysicalPc.get _ _ H 260591 5 866 28 ltac:(vm_compute;auto)))).
   + unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto.
 - intros k K _ q. exact (updated _ _ _ K).
Qed.
Theorem head init env s j : DutTrace.legal init env s (S j) ->
 size (cycle s (S j))<>0 ->
 exists t,(0<t)%nat /\ WalkIqOrigin.source s (S j)=Some t.
Proof.
 intros L P. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PhysicalPc.get _ _ H 260591 5 866 28 ltac:(vm_compute;auto))) as N.
 change (0<=size (cycle s (S j))<32) in N.
 pose proof (proj2 (maintained _ _ _ _ L) 0 ltac:(lia)) as T.
 rewrite Z.add_0_r,Z.mod_small in T by exact (proj1 (PhysicalPc.get _ _ H 260608 4 866 45 ltac:(vm_compute;auto))).
 exact T.
Qed.
End IqOccupied.
