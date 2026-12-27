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
From Huma Require Import HumaDutMatchFtqPorts HumaDutMatchFtqRead HumaDutMatchFtq
  HumaDutMatchFtqView HumaDutMatchPort HumaDutStqPack HumaDutStq HumaDutMatchFtqLogic
  HumaDutMatchDiag HumaDutPtwNextHit HumaDutTvec.
Import MatchFtqPorts MatchFtqRead MatchDiag.
From Huma Require Import HumaDutMatchDiagLive HumaDutMatchDiagVa HumaDutMatchDiagField
  HumaDutMatchDiagTrace HumaDutMatchDiagJoint.
Import MatchDiagLive MatchDiagVa MatchDiagTrace MatchDiagField MatchDiagJoint.
Module MatchDiagAll.
Definition ports st :=
  forall n, (80<=n<112)%nat -> DutTrace.guarded st (nth n assert_ports (0,0)).
Definition consistent st i g :=
  let l:=lane st i in
  lane_bit (view g Valid) l=1 /\
  pc_for g l=expected st i /\
  view g Va mod 64 + 4*l < 64 /\
  view g Fault=rob_fault st i.
Definition invariant env snapshots j :=
  let st:=fst (snapshots j) in
  forall i, (i<8)%nat -> active env j st i -> consistent st i (selected snapshots j i).
Lemma upper x : 0<=x<2^32 -> high x = x / 64.
Proof.
  intro X. unfold high. rewrite bitSlice_alt by lia. unfold bitSlice'.
  change (x / 64 mod 67108864 = x / 64). apply Z.mod_small.
  split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia].
Qed.
Lemma no_cross x l : 0<=x<2^32 -> 0<=l<8 ->
  (high ((x+l*4) mod 2^32)=high x <-> x mod 64 + 4*l < 64).
Proof.
  intros X L. rewrite !upper by (try exact X;apply Z.mod_pos_bound;lia).
  pose proof (Z.div_mod x 64 ltac:(lia)). pose proof (Z.mod_pos_bound x 64 ltac:(lia)).
  pose proof (Z.div_mod ((x+l*4) mod 2^32) 64 ltac:(lia)).
  pose proof (Z.mod_pos_bound ((x+l*4) mod 2^32) 64 ltac:(lia)).
  destruct (Z_lt_ge_dec (x+l*4) (2^32)).
  - rewrite (Z.mod_small (x+l*4) (2^32) ltac:(lia)) in *. lia.
  - replace ((x+l*4) mod 2^32) with (x+l*4-2^32) in *.
    + lia.
    + symmetry. rewrite Z.mod_eq by lia.
      assert ((x+l*4)/2^32=1) by (symmetry;apply Z.div_unique with (r:=x+l*4-2^32);lia).
      lia.
Qed.
Lemma slot start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st:=fst (snapshots j) in
  ((forall n, (n<4)%nat -> DutTrace.guarded st (report i n)) <->
   (active env j st i -> consistent st i (selected snapshots j i))).
Proof.
  intros L I st. set (g:=selected snapshots j i).
  destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H.
  pose proof (proj1 (MatchDiagLive.offset _ _ H _ I)) as B.
  assert (V:0<=view g Va<2^32).
  { unfold view. change (0<=bitSlice g 415 447<2^32).
    rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
  pose proof (no_cross _ _ V B) as E.
  change (high (pc_for g (lane st i))=high (view g Va) <-> view g Va mod 64 + 4*lane st i <64) in E.
  assert (R : forall n, (n<4)%nat ->
    (DutTrace.guarded st (report i n) <->
      (active env j st i -> checks g st i n))) by
     (intros n N;exact (reduction _ _ _ _ _ _ L I N)).
  unfold consistent. cbv zeta.
  split.
  - intros A G.
    pose proof (fun n N => proj1 (R n N) (A n N) G) as D.
    exact (conj (D 0%nat ltac:(lia)) (conj (D 1%nat ltac:(lia))
      (conj (proj1 E (D 2%nat ltac:(lia))) (D 3%nat ltac:(lia))))).
  - intros A n N. apply (proj2 (R _ N)). intro G. destruct (A G) as [F [T [M P]]].
    destruct n as [|[|[|[|n]]]];[exact F|exact T|exact (proj2 E M)|exact P|lia].
Qed.
Theorem reduction_all start env snapshots j :
  DutTrace.legal start env snapshots j ->
  (ports (fst (snapshots j)) <-> invariant env snapshots j).
Proof.
  intro L. unfold invariant,ports. cbv zeta. split.
  - intros D i I. apply (proj1 (slot _ _ _ _ _ L I)). intros n N. apply D. lia.
  - intros D n N. set (i:=((n-80)/4)%nat).
    set (k:=((n-80) mod 4)%nat).
    pose proof (Nat.div_mod (n-80) 4 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (n-80) 4 ltac:(lia)).
    assert (I:(i<8)%nat) by (unfold i;lia).
    replace n with (80+4*i+k)%nat by (unfold i,k;lia).
    exact (proj2 (slot _ _ _ _ _ L I) (D i I) k ltac:(unfold k;lia)).
Qed.
End MatchDiagAll.
