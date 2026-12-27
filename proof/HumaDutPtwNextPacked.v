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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
Module PtwPacked.
Import ArbBus StqWrite.
Definition high := Tap 160008 29 (Some 18) 406 679.
Definition line n:=Tap (PtwSelect.out (PtwSelect.lane n)) 1 None 431 (522+n).
Definition packet :=
  (Cat (Cat (Cat (Wire 10 high)
    (Cat (Wire 1 (Tap 329742 1 None 431 531))
    (Wire 1 (Tap 329747 1 None 431 530))))
    (Cat (Cat (Wire 1 (Tap 329751 1 None 431 529))
    (Wire 1 (Tap 329755 1 None 431 528)))
    (Cat (Wire 1 (Tap 329760 1 None 431 527))
    (Wire 1 (Tap 329764 1 None 431 526)))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 329769 1 None 431 525))
    (Wire 1 (Tap 329774 1 None 431 524)))
    (Cat (Wire 1 (Tap 329779 1 None 431 523))
    (Wire 1 (Tap 329784 1 None 431 522))))
    (Cat (Cat (Wire 1 (Tap 329789 1 None 431 521))
    (Wire 1 (Tap 329795 1 None 431 520)))
    (Cat (Wire 1 (Tap 329799 1 None 431 519))
    (Wire 1 (Tap 329803 1 None 431 518)))))
    (Cat (Cat (Cat (Wire 1 (Tap 329808 1 None 431 517))
    (Wire 1 (Tap 329812 1 None 431 516)))
    (Cat (Wire 1 (Tap 329817 1 None 431 515))
    (Wire 1 (Tap 329821 1 None 431 514))))
    (Cat (Cat (Wire 1 (Tap 329826 1 None 431 513))
    (Wire 1 (Tap 329830 1 None 431 512)))
    (Cat (Wire 1 (Tap 329834 1 None 431 511))
    (Wire 1 (Tap 329839 1 None 431 510))))))).
Lemma cert : valid packet /\
  row_at cells 434 4=Some (assignment 329732 32 (VExprCond (node 160083) (expr packet) (node 329858))).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma position n : (n<10)%nat ->
   ArbBus.field packet (12+Z.of_nat n) 1=Some (Some (line n)).
Proof. do 10 (destruct n;[reflexivity|]);lia. Qed.
Lemma output_word d st : observed d st -> routed d st -> PtwSelect.valid st ->
  word st 329866=val st packet.
Proof.
  intros H U (X & Y & Z0). destruct PtwSelect.controls as [A [B C]].
  pose proof (tap_bit _ _ H _ _ _ A) as I.
  pose proof (tap_bit _ _ H _ _ _ B) as J.
  pose proof (tap_bit _ _ H _ _ _ C) as K.
  rewrite X in I. rewrite Y in J. rewrite Z0 in K.
  pose proof (LoadLogic.mux d st H 329732 434 4 32 160083 (expr packet) (node 329858)
    true (val st packet) (word st 329858) (proj2 cert) ltac:(lia) K
    (evaluate _ _ _ H (proj1 cert)) (PhysicalPc.get _ _ H 329858 32 380 518 ltac:(vm_compute;auto))) as P.
  pose proof (PtwAddress.inactive d st H U 329734 436 961 160082 381495 329732 899 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) J P) as Q.
  pose proof (PtwAddress.inactive d st H U 329735 440 625 160081 381496 329734 900 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) I Q) as R.
  pose proof (LoadLogic.mux d st H 329852 444 88 32 160082 (RV.lit 32 0) (node 329735)
    false 0 _ ltac:(vm_compute;reflexivity) ltac:(lia) J ltac:(split;[lia|reflexivity]) R) as S0.
  pose proof (PtwAddress.inactive d st H U 329853 447 577 160081 381575 329852 979 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) I S0) as T.
  exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 329866 451 215 32 160081
    (expr (Cat (Wire 20 (Tap 158937 20 None 110 171)) (Zero 12))) (node 329853) false _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) I
    (evaluate d st (Cat (Wire 20 (Tap 158937 20 None 110 171)) (Zero 12)) H
      ltac:(vm_compute;repeat constructor;discriminate)) T)).
Qed.
End PtwPacked.
