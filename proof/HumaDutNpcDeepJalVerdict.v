From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutNpc HumaDutNpcNextBru HumaDutNpcNextCond HumaDutNpcDeepIqBranch.

Module NpcDeepJalVerdict.
Import NpcNextBru PhysicalPc.
Definition prediction st l := flag st (lane l 236626)=true /\
 word st (lane l 236625)=(addr st l+imm st l) mod 2^32.
Section Lane.
Variables d st:State.
Hypothesis H:observed d st.
Lemma correct0 : op st false=0 -> src st false=false -> prediction st false ->
 RobExecute.candidate st false=false.
Proof.
 change (word st 236633=0 -> flag st 236637=false ->
   flag st 236626=true /\ word st 236625=(word st 236634+word st 236629) mod 2^32 -> RobExecute.candidate st false=false).
 intros Op S0 [T E].
  pose proof (get _ _ H 236639 32 849 667 ltac:(vm_compute;auto)) as A.
  pose proof (get _ _ H 236633 5 849 661 ltac:(vm_compute;auto)) as O.
  pose proof (get _ _ H 236634 32 849 662 ltac:(vm_compute;auto)) as C.
  pose proof (get _ _ H 236629 32 849 657 ltac:(vm_compute;auto)) as I.
  pose proof (NpcNextCond.iszero _ _ H 56530 8 849 236633 5 _ ltac:(vm_compute;reflexivity) O) as J.
  pose proof (CsrIrq.land _ _ H 56540 32 388 56530 236637 _ _ ltac:(vm_compute;reflexivity) J
    (tap_bit _ _ H 236637 849 665 ltac:(vm_compute;auto))) as JR.
  pose proof (Npc.add_ok _ _ H 56541 8 845 236639 236629 _ _ ltac:(vm_compute;reflexivity) A I) as X.
  pose proof (Npc.add_ok _ _ H 56542 8 846 236634 236629 _ _ ltac:(vm_compute;reflexivity) C I) as Y.
  pose proof (LoadLogic.mux _ _ H 56543 94 696 32 56540 (jr 56541 8 845) (node 56542) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) JR (indirect _ _ H 56541 8 845 _ ltac:(vm_compute;auto) X) Y) as Z0.
 pose proof (CsrIrq.lor d st H 56545 108 80 56530 56544 _ _ ltac:(vm_compute;reflexivity)
  J (tap_bit d st H 56544 104 605 ltac:(vm_compute;auto))) as W.
 pose proof (NpcDeepIqBranch.equal d st H (ReadZero.L 56547 104 606) 32 (node 236625) (node 56543) _ _
  ltac:(vm_compute;reflexivity) (get d st H 236625 32 849 653 ltac:(vm_compute;auto)) Z0) as EQ.
 pose proof (CsrIrq.land d st H 56548 108 81 236626 56547 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 236626 849 654 ltac:(vm_compute;auto)) EQ) as F.
 pose proof (Stq.neg d st H (Stq.Pin 56550 114 769) (node 56548) _ ltac:(vm_compute;reflexivity) F) as N.
 rewrite Op in W. rewrite T,Op,S0,E in N. cbn [orb andb] in W,N. rewrite Z.eqb_refl in N.
 pose proof (tap_bit d st H 236626 849 654 ltac:(vm_compute;auto)) as PT.
 assert (B:PhysicalGuard.read d st 56551 false).
 { apply (compute d st H 56551 1 118 376 (VExprCond (node 56545) (node 56550) (node 236626)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W,N,PT. cbn [Stq.id] in N. rewrite W,N,PT. reflexivity. }
 pose proof (CsrIrq.land d st H 53518 297 811 53144 56551 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 53144 296 113 ltac:(vm_compute;auto)) B) as Z.
 exact (eq_trans (ReadRoute.bit_value _ _ _ _ Z) (andb_false_r _)).
Qed.
Lemma correct1 : op st true=0 -> src st true=false -> prediction st true ->
 RobExecute.candidate st true=false.
Proof.
 change (word st 236662=0 -> flag st 236666=false ->
   flag st 236655=true /\ word st 236654=(word st 236663+word st 236658) mod 2^32 -> RobExecute.candidate st true=false).
 intros Op S0 [T E].
  pose proof (get _ _ H 236668 32 849 696 ltac:(vm_compute;auto)) as A.
  pose proof (get _ _ H 236662 5 849 690 ltac:(vm_compute;auto)) as O.
  pose proof (get _ _ H 236663 32 849 691 ltac:(vm_compute;auto)) as C.
  pose proof (get _ _ H 236658 32 849 686 ltac:(vm_compute;auto)) as I.
  pose proof (NpcNextCond.iszero _ _ H 56554 8 868 236662 5 _ ltac:(vm_compute;reflexivity) O) as J.
  pose proof (CsrIrq.land _ _ H 56564 32 398 56554 236666 _ _ ltac:(vm_compute;reflexivity) J
    (tap_bit _ _ H 236666 849 694 ltac:(vm_compute;auto))) as JR.
  pose proof (Npc.add_ok _ _ H 56565 8 860 236668 236658 _ _ ltac:(vm_compute;reflexivity) A I) as X.
  pose proof (Npc.add_ok _ _ H 56566 8 861 236663 236658 _ _ ltac:(vm_compute;reflexivity) C I) as Y.
  pose proof (LoadLogic.mux _ _ H 56567 94 700 32 56564 (jr 56565 8 860) (node 56566) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) JR (indirect _ _ H 56565 8 860 _ ltac:(vm_compute;auto) X) Y) as Z0.
 pose proof (CsrIrq.lor d st H 56569 108 82 56554 56568 _ _ ltac:(vm_compute;reflexivity)
  J (tap_bit d st H 56568 104 607 ltac:(vm_compute;auto))) as W.
 pose proof (NpcDeepIqBranch.equal d st H (ReadZero.L 56571 104 609) 32 (node 236654) (node 56567) _ _
  ltac:(vm_compute;reflexivity) (get d st H 236654 32 849 682 ltac:(vm_compute;auto)) Z0) as EQ.
 pose proof (CsrIrq.land d st H 56572 108 83 236655 56571 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 236655 849 683 ltac:(vm_compute;auto)) EQ) as F.
 pose proof (Stq.neg d st H (Stq.Pin 56573 114 771) (node 56572) _ ltac:(vm_compute;reflexivity) F) as N.
 rewrite Op in W. rewrite T,Op,S0,E in N. cbn [orb andb] in W,N. rewrite Z.eqb_refl in N.
 pose proof (tap_bit d st H 236655 849 683 ltac:(vm_compute;auto)) as PT.
 assert (B:PhysicalGuard.read d st 56574 false).
 { apply (compute d st H 56574 1 118 377 (VExprCond (node 56569) (node 56573) (node 236655)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W,N,PT. cbn [Stq.id] in N. rewrite W,N,PT. reflexivity. }
 pose proof (CsrIrq.land d st H 53529 297 817 53166 56574 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit d st H 53166 296 114 ltac:(vm_compute;auto)) B) as Z.
 exact (eq_trans (ReadRoute.bit_value _ _ _ _ Z) (andb_false_r _)).
Qed.
Theorem correct l : op st l=0 -> src st l=false -> prediction st l -> RobExecute.candidate st l=false.
Proof. destruct l;[exact correct1|exact correct0]. Qed.
End Lane.
End NpcDeepJalVerdict.
