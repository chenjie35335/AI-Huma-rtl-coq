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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
Module NpcNextBru.
Definition lane (l:bool) k := if l then k+29 else k.
Definition diag st (l:bool) := word st (if l then 56570 else 56546).
Definition op st l := word st (lane l 236633).
Definition func st l := word st (lane l 236627).
Definition src st l := flag st (lane l 236637).
Definition short st l := flag st (lane l 236624).
Definition x st l := word st (lane l 236639).
Definition y st l := word st (lane l 236641).
Definition imm st l := word st (lane l 236629).
Definition addr st l := word st (lane l 236634).
Definition result st l :=
  let j := op st l =? 0 in
  if j || ((op st l =? 2) && NpcNextCond.condition (func st l) (x st l) (y st l))
  then if j && src st l then NpcNextMux.even ((x st l + imm st l) mod 2^32)
       else (addr st l + imm st l) mod 2^32
  else (addr st l + if short st l then 2 else 4) mod 2^32.
Definition jr k p n := join 32 1 (tap_expr 31 (Tap k 32 (Some 1) p n)) (RV.lit 1 0).
Section Run.
Variables d st : State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Lemma indirect k p n z : located p n k 32 -> holds d st k 32 z ->
  Select.good d st 32 (jr k p n) (NpcNextMux.even z).
Proof.
  intros T Z0. rewrite <- (UValue.pin_value _ _ H k p n _ T (proj2 Z0)).
  destruct (Bus.good_tap d st H 31 (Tap k 32 (Some 1) p n) ltac:(lia)
    ltac:(split;[exact T|vm_compute;repeat constructor;discriminate])) as [U0 X].
  change (0 <= bitSlice (word st k) 1 32 < 2^31) in U0.
  pose proof (proj1 (get _ _ H k 32 p n T)) as V.
  pose proof (Z.div_mod (word st k) 2 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (word st k) 2 ltac:(lia)) as B0.
  assert (R:bitSlice (word st k) 1 32 = word st k/2).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_small. change (0 <= word st k/2 < 2^31). lia. }
  split.
  - unfold NpcNextMux.even;lia.
  - pose proof (join_value d st 31 1 _ (RV.lit 1 0) _ 0 ltac:(lia) ltac:(lia) X eq_refl) as J.
    change (ev d st (jr k p n) = value 32 (parts (bitSlice (word st k) 1 32) 0 31 1)) in J.
    unfold parts in J. rewrite (Z.mod_small _ _ U0),Z.mod_0_l,Z.lor_0_r,Z.shiftl_mul_pow2,R in J by lia. exact J.
Qed.
Lemma bru0 : diag st false = result st false.
Proof.
  pose proof (get _ _ H 236639 32 849 667 ltac:(vm_compute;auto)) as A.
  pose proof (get _ _ H 236641 32 849 669 ltac:(vm_compute;auto)) as B.
  pose proof (get _ _ H 236627 3 849 655 ltac:(vm_compute;auto)) as F.
  pose proof (get _ _ H 236633 5 849 661 ltac:(vm_compute;auto)) as O.
  pose proof (get _ _ H 236634 32 849 662 ltac:(vm_compute;auto)) as C.
  pose proof (get _ _ H 236629 32 849 657 ltac:(vm_compute;auto)) as I.
  destruct (NpcNextCond.compare _ _ H 236639 236641 _ _ 56531 56533 56534 8 836 8 837 8 838
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A B) as [E [L V]].
  pose proof (Stq.neg _ _ H (Stq.Pin 56535 32 385) (node 56531) _ ltac:(vm_compute;reflexivity) E) as NE.
  pose proof (Stq.neg _ _ H (Stq.Pin 56536 32 386) (node 56533) _ ltac:(vm_compute;reflexivity) L) as NL.
  pose proof (Stq.neg _ _ H (Stq.Pin 56537 32 387) (node 56534) _ ltac:(vm_compute;reflexivity) V) as NV.
  destruct (U 379896 7%nat 1550%nat ltac:(vm_compute;auto)) as [v R].
  pose proof (NpcNextCond.run _ _ H 324735 94 695 324742 379896 56531 56535 56533 56536 56534 56537 _ _ _ _
    ltac:(vm_compute;reflexivity) R (proj1 F)
    (NpcNextCond.iszero _ _ H 324742 8 844 236627 3 _ ltac:(vm_compute;reflexivity) F)
    (NpcNextCond.equal _ _ H 324741 8 843 236627 3 _ 1 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324740 8 842 236627 3 _ 4 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324739 8 841 236627 3 _ 5 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324738 8 840 236627 3 _ 6 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324737 8 839 236627 3 _ 7 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    E NE L NL V NV) as D.
  pose proof (NpcNextCond.iszero _ _ H 56530 8 849 236633 5 _ ltac:(vm_compute;reflexivity) O) as J.
  pose proof (NpcNextCond.equal _ _ H 56529 8 848 236633 5 _ 2 ltac:(vm_compute;reflexivity) ltac:(lia) O) as BR.
  pose proof (CsrIrq.land _ _ H 56544 104 605 56529 324735 _ _ ltac:(vm_compute;reflexivity) BR D) as T.
  pose proof (CsrIrq.lor _ _ H 56545 108 80 56530 56544 _ _ ltac:(vm_compute;reflexivity) J T) as W.
  pose proof (CsrIrq.land _ _ H 56540 32 388 56530 236637 _ _ ltac:(vm_compute;reflexivity) J
    (tap_bit _ _ H 236637 849 665 ltac:(vm_compute;auto))) as JR.
  pose proof (LoadLogic.mux _ _ H 56538 8 835 32 236624 (RV.lit 32 2) (RV.lit 32 4) _ 2 4
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 236624 849 652 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as S.
  pose proof (Npc.add_ok _ _ H 56539 32 384 236634 56538 _ _ ltac:(vm_compute;reflexivity) C S) as P.
  pose proof (Npc.add_ok _ _ H 56541 8 845 236639 236629 _ _ ltac:(vm_compute;reflexivity) A I) as X.
  pose proof (Npc.add_ok _ _ H 56542 8 846 236634 236629 _ _ ltac:(vm_compute;reflexivity) C I) as Y.
  pose proof (LoadLogic.mux _ _ H 56543 94 696 32 56540 (jr 56541 8 845) (node 56542) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) JR (indirect 56541 8 845 _ ltac:(vm_compute;auto) X) Y) as Z0.
  pose proof (LoadLogic.mux _ _ H 56546 114 768 32 56545 (node 56543) (node 56539) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W Z0 P) as Z1.
  exact (UValue.pin_value _ _ H 56546 114 768 _ ltac:(vm_compute;auto) (proj2 Z1)).
Qed.
Lemma bru1 : diag st true = result st true.
Proof.
  pose proof (get _ _ H 236668 32 849 696 ltac:(vm_compute;auto)) as A.
  pose proof (get _ _ H 236670 32 849 698 ltac:(vm_compute;auto)) as B.
  pose proof (get _ _ H 236656 3 849 684 ltac:(vm_compute;auto)) as F.
  pose proof (get _ _ H 236662 5 849 690 ltac:(vm_compute;auto)) as O.
  pose proof (get _ _ H 236663 32 849 691 ltac:(vm_compute;auto)) as C.
  pose proof (get _ _ H 236658 32 849 686 ltac:(vm_compute;auto)) as I.
  destruct (NpcNextCond.compare _ _ H 236668 236670 _ _ 56555 56556 56557 8 851 8 852 8 853
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A B) as [E [L V]].
  pose proof (Stq.neg _ _ H (Stq.Pin 56558 32 390) (node 56555) _ ltac:(vm_compute;reflexivity) E) as NE.
  pose proof (Stq.neg _ _ H (Stq.Pin 56559 32 391) (node 56556) _ ltac:(vm_compute;reflexivity) L) as NL.
  pose proof (Stq.neg _ _ H (Stq.Pin 56560 32 392) (node 56557) _ ltac:(vm_compute;reflexivity) V) as NV.
  destruct (U 379893 7%nat 1547%nat ltac:(vm_compute;auto)) as [v R].
  pose proof (NpcNextCond.run _ _ H 324722 94 697 324728 379893 56555 56558 56556 56559 56557 56560 _ _ _ _
    ltac:(vm_compute;reflexivity) R (proj1 F)
    (NpcNextCond.iszero _ _ H 324728 8 859 236656 3 _ ltac:(vm_compute;reflexivity) F)
    (NpcNextCond.equal _ _ H 324727 8 858 236656 3 _ 1 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324726 8 857 236656 3 _ 4 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324725 8 856 236656 3 _ 5 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324724 8 855 236656 3 _ 6 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    (NpcNextCond.equal _ _ H 324723 8 854 236656 3 _ 7 ltac:(vm_compute;reflexivity) ltac:(lia) F)
    E NE L NL V NV) as D.
  pose proof (NpcNextCond.iszero _ _ H 56554 8 868 236662 5 _ ltac:(vm_compute;reflexivity) O) as J.
  pose proof (NpcNextCond.equal _ _ H 56553 8 867 236662 5 _ 2 ltac:(vm_compute;reflexivity) ltac:(lia) O) as BR.
  pose proof (CsrIrq.land _ _ H 56568 104 607 56553 324722 _ _ ltac:(vm_compute;reflexivity) BR D) as T.
  pose proof (CsrIrq.lor _ _ H 56569 108 82 56554 56568 _ _ ltac:(vm_compute;reflexivity) J T) as W.
  pose proof (CsrIrq.land _ _ H 56564 32 398 56554 236666 _ _ ltac:(vm_compute;reflexivity) J
    (tap_bit _ _ H 236666 849 694 ltac:(vm_compute;auto))) as JR.
  pose proof (LoadLogic.mux _ _ H 56562 8 850 32 236653 (RV.lit 32 2) (RV.lit 32 4) _ 2 4
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 236653 849 681 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as S.
  pose proof (Npc.add_ok _ _ H 56563 32 389 236663 56562 _ _ ltac:(vm_compute;reflexivity) C S) as P.
  pose proof (Npc.add_ok _ _ H 56565 8 860 236668 236658 _ _ ltac:(vm_compute;reflexivity) A I) as X.
  pose proof (Npc.add_ok _ _ H 56566 8 861 236663 236658 _ _ ltac:(vm_compute;reflexivity) C I) as Y.
  pose proof (LoadLogic.mux _ _ H 56567 94 700 32 56564 (jr 56565 8 860) (node 56566) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) JR (indirect 56565 8 860 _ ltac:(vm_compute;auto) X) Y) as Z0.
  pose proof (LoadLogic.mux _ _ H 56570 114 770 32 56569 (node 56567) (node 56563) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W Z0 P) as Z1.
  exact (UValue.pin_value _ _ H 56570 114 770 _ ltac:(vm_compute;auto) (proj2 Z1)).
Qed.
Lemma both l : diag st l = result st l.
Proof. destruct l; [exact bru1|exact bru0]. Qed.
End Run.
End NpcNextBru.
