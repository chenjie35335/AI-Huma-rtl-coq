From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
Module ContAdjacent.
Import MatchFtqRead.
Definition at_pc env snapshots j i :=
 MatchDiagJoint.pc_for (MatchSource.group env snapshots j i) (lane (fst (snapshots j)) i).
Lemma at_cur env snapshots j i :
 (i<8)%nat -> MatchSource.diagnostics env snapshots j ->
 MatchDiagJoint.active env j (fst (snapshots j)) i ->
 cur (fst (snapshots j)) i=at_pc env snapshots j i.
Proof.
 intros I D A. symmetry. unfold at_pc.
 pose proof (proj1 (proj2 (D i I A))) as Q.
 unfold cur. rewrite (proj1 (NpcCert.table _ _ I)).
 revert Q. do 8 (destruct i;[exact (fun X=>X)|]). lia.
Qed.
Lemma adjacent g x y z : 0<=x<8 -> 0<=y<8 ->
 (MatchDiagJoint.pc_for g y = (MatchDiagJoint.pc_for g x+PhysicalPc.branch z 2 4) mod 2^32 <-> z=0 /\ y=x+1).
Proof.
 intros X Y. unfold MatchDiagJoint.pc_for.
 rewrite Z.add_mod_idemp_l by lia.
 split.
 - unfold PhysicalPc.branch. intro E. apply (f_equal (fun z=>z mod 64)) in E. cbn beta in E.
   rewrite !Z.mod_mod_divide in E by (try lia; exists 67108864; reflexivity).
   pose proof (Z.div_mod (MatchDiagTrace.view g MatchDiagField.Va+y*4) 64 ltac:(lia)).
   pose proof (Z.div_mod (MatchDiagTrace.view g MatchDiagField.Va+x*4+(if z=?0 then 4 else 2)) 64 ltac:(lia)).
   destruct (z=?0) eqn:Z;[apply Z.eqb_eq in Z|];lia.
 - intros [-> ->]. unfold PhysicalPc.branch. rewrite Z.eqb_refl. f_equal. ring.
Qed.

Definition sequential env snapshots j i :=
 let st:=fst (snapshots j) in
 if ftq st i =? ftq st (S i) then
   (match MatchSource.provenance_at env snapshots j i with
    | MatchFront.Sent _ => True
    | MatchFront.Prior _ => word st (Npc.rvc i)=0 end) /\
   lane st (S i)=lane st i+1
 else at_pc env snapshots j (S i) =
   (at_pc env snapshots j i +
     match MatchSource.provenance_at env snapshots j i with
     | MatchFront.Sent _ => 4
     | MatchFront.Prior _ => Npc.step st i end) mod 2^32.
Lemma linear start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<7)%nat ->
 (at_pc env snapshots j (S i)=(at_pc env snapshots j i+Npc.step (fst (snapshots j)) i) mod 2^32
  <-> sequential env snapshots j i).
Proof.
 intros L I. unfold sequential. cbv zeta. set (st:=fst (snapshots j)).
 destruct (_ =? _) eqn:Q.
 - apply Z.eqb_eq in Q.
   assert (G:MatchSource.group env snapshots j (S i)=MatchSource.group env snapshots j i).
   { unfold MatchSource.group,MatchSource.provenance_at,MatchFront.cycle. f_equal. f_equal. symmetry. exact Q. }
   destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
   pose proof (proj1 (proj2 (read d st i H U ltac:(lia)))) as X.
   pose proof (proj1 (proj2 (read d st (S i) H U ltac:(lia)))) as Y.
   unfold at_pc,Npc.step. fold st. rewrite G,(adjacent _ _ _ _ X Y).
   destruct (MatchSource.provenance_at env snapshots j i) eqn:A;[reflexivity|].
   pose proof (PclenShared.fixed start env snapshots j i _ L ltac:(lia) A) as R. fold st in R. tauto.
 - destruct (MatchSource.provenance_at env snapshots j i) eqn:A;[reflexivity|].
   pose proof (PclenShared.fixed start env snapshots j i _ L ltac:(lia) A) as R. fold st in R.
   unfold Npc.step. rewrite R. reflexivity.
Qed.

Definition path env snapshots j i :=
 let st:=fst (snapshots j) in
 rst st=true -> active st (S i)=true ->
 if Npc.ctl st i then at_pc env snapshots j (S i)=Npc.target st i
 else sequential env snapshots j i.
Theorem equivalent start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<7)%nat ->
 MatchSource.diagnostics env snapshots j ->
 (ContSame.transition (fst (snapshots j)) i <-> path env snapshots j i).
Proof.
 intros L I D. unfold path,ContSame.transition.
 set (st:=fst (snapshots j)).
 assert (K:rst st=true -> active st (S i)=true ->
    (cur st (S i)=ContSame.local_target st i <->
     if Npc.ctl st i then at_pc env snapshots j (S i)=Npc.target st i
     else sequential env snapshots j i)).
 { intros R A.
   destruct (DutInput.at_edge _ _ _ _ L) as [d [H [Y _]]].
   destruct (DutEnvironment.sync _ _ _ _ L) as [b [B _]].
   pose proof (ReadRoute.bit_value d st 2 b (eq_trans (Y _ _ _ Retire.reset_row) (proj2 B))) as P.
   unfold rst in R. rewrite P in R. subst b.
   apply Z.eqb_eq in A.
   pose proof (ContPrefix.preceding d st H (S i) i ltac:(lia) ltac:(lia) A) as F.
   pose proof (at_cur env snapshots j (S i) ltac:(lia) D (conj B A)) as U.
   pose proof (at_cur env snapshots j i ltac:(lia) D (conj B F)) as V.
   fold st in U,V. rewrite U. unfold ContSame.local_target.
   destruct (Npc.ctl st i);[reflexivity|]. unfold Npc.advance,cur in *.
   rewrite V. exact (linear start env snapshots j i L I). }
 split;intros T R A;[exact (proj1 (K R A) (T R A))|exact (proj2 (K R A) (T R A))].
Qed.

End ContAdjacent.
