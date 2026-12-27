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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore HumaDutCsrIrq
 HumaDutReadRoute HumaDutRetire HumaDutEdge HumaDutEdgeRetire HumaDutPriority
 HumaDutIrqWindow HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDoneOccupancy
 HumaDutSafety HumaDutMemReadyDone HumaDutTrapNextReplay
 HumaDutTrapNext HumaDutContNextGate HumaDutMatchDiagJoint.
Local Open Scope Z_scope.
From Huma Require Import HumaDutInput HumaDutRobDoneHead HumaDutRobDoneSpan HumaDutRobDoneCapacity
 HumaDutRobDoneRoom HumaDutRobDoneTally HumaDutRobDoneRedirect HumaDutRobDoneRecovery HumaDutResetEmpty.
Module ResetDispatch.
Import Bus Frame NativeStore LoadLogic ResetEmpty.
Lemma lane f d st k p n a r :
 observed f st -> observed d st -> PhysicalGuard.read f st 2 false ->
 row_at cells p n=Some (assignment k 1 (VExprCond (node 2) (node a) (RV.lit 1 0))) ->
 located 527 r a 1 -> rd d st k=value 1 0.
Proof.
 intros H G B E T. rewrite (read_eq _ _ _ (proj1 (Frame.lookup d st G _ _ _ E))).
 rewrite <- (read_eq _ _ _ (proj1 (Frame.lookup f st H _ _ _ E))).
 destruct (typed f st H _ _ _ _ T) as [Y [v [V F]]].
 exact (RobHead.g f st H _ _ _ _ _ _ false v E ltac:(lia) B ltac:(lia) V (eq_trans Y F)).
Qed.
Definition two a b:=join 2 1 (node a) (node b).
Definition offers:=join 8 4 (join 4 2 (two 273591 273593) (two 273595 273597))
   (join 4 2 (two 273600 273602) (two 273604 273606)).
Lemma reset_offers start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> word (fst (snapshots (S j))) 235779=0.
Proof.
 intros L R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose (st:=fst (snapshots j)). fold st in H,U.
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [G [A _]]].
 assert (B:PhysicalGuard.read f st 2 false) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
 pose proof (lane f d st 273591 532 6 7229 200 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L0.
 pose proof (lane f d st 273593 531 814 7211 197 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L1.
 pose proof (lane f d st 273595 531 780 7194 194 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L2.
 pose proof (lane f d st 273597 531 746 7177 191 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L3.
 pose proof (lane f d st 273600 531 712 7160 188 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L4.
 pose proof (lane f d st 273602 531 678 7143 185 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L5.
 pose proof (lane f d st 273604 531 644 7126 182 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L6.
 pose proof (lane f d st 273606 531 610 7108 179 G H B ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as L7.
 assert (Row:row_at cells 848 1138=Some (RV.Eqn 235779 8 true None (RV.resize 8 offers))) by (vm_compute;reflexivity).
 assert (E:NS.rhs d st (RV.Eqn 235779 8 true None (RV.resize 8 offers))=value 8 0).
 { unfold NS.rhs,offers,two,join,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
   unfold rd in L0,L1,L2,L3,L4,L5,L6,L7. rewrite L0,L1,L2,L3,L4,L5,L6,L7. reflexivity. }
 pose proof (U _ _ _ Row eq_refl eq_refl _ E) as V.
 cbn [RV.lhs] in V. unfold word. rewrite V. reflexivity.
Qed.
Theorem empty_again start env snapshots j :
 DutTrace.legal start env snapshots (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 Done.count (fst (snapshots (S (S j))))=0.
Proof.
 intros L R. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b B].
 rewrite (RobOccupancy.on_trace _ _ _ _ b L B).
 destruct b;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose (st:=fst (snapshots (S j))). fold st in H |- *.
 assert (E:Done.count st=0) by exact (RobOccupancy.on_trace _ _ _ _ false K R).
 destruct (empty _ _ H E) as [N F].
 assert (T:flag st 57664=false).
 { destruct (flag st 57664) eqn:Q;[|reflexivity].
   pose proof (proj1 (RobRedirect.edge _ _ _ _ K (conj Q F))) as Z.
   discriminate (Retire.unique _ _ _ _ _ Z R). }
 pose proof (RobCapacity.on_trace _ _ _ _ K) as [V [Used _]].
 fold st in V,Used. rewrite (proj1 (RobCapacity.step _ _ H V)).
 unfold RobCapacity.next_count. rewrite F,T,E.
 pose proof (proj1 (RobRoom.tally_bound _ _ H 8 ltac:(lia))) as Le.
 pose proof (proj1 (RobTally.range (RobTally.take st) 8)) as G.
 unfold RobTally.offer in Le. pose proof (reset_offers _ _ _ _ K R) as A. fold st in A. rewrite A in Le.
 change (RobTally.tally (RobTally.take st) 8 <= 0) in Le.
 rewrite (RobTally.incoming _ _ H). lia.
Qed.
End ResetDispatch.
