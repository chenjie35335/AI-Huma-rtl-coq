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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutArbBus HumaDutRobDoneExecute HumaDutWbBase HumaDutStqWrite.
Module RobIssueData.
Import ArbBus RobExecute.
Definition new0 := (Cat (Cat (Cat (Wire 32 (Tap 129890 32 None 324 44))
    (Wire 1 (Tap 129910 1 None 312 130)))
    (Cat (Wire 1 (Tap 129925 1 None 312 131))
    (Wire 32 (Tap 129940 32 None 307 207))))
    (Cat (Cat (Cat (Wire 7 (Tap 32599 165 (Some 158) 296 64))
    (Wire 32 (Tap 332184 32 None 650 805)))
    (Cat (Wire 32 (Tap 330912 32 None 650 823))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 32599 165 (Some 131) 296 64))
    (Wire 3 (Tap 32599 165 (Some 125) 296 64)))
    (Cat (Wire 82 (Tap 32599 165 (Some 38) 296 64))
    (Wire 26 (Tap 32599 165 (Some 0) 296 64)))))).
Definition old0 := (Cat (Cat (Cat (Cat (Wire 32 (Tap 236634 32 None 849 662))
    (Wire 1 (Tap 236626 1 None 849 654)))
    (Cat (Wire 1 (Tap 236624 1 None 849 652))
    (Wire 32 (Tap 236625 32 None 849 653))))
    (Cat (Cat (Cat (Wire 7 (Tap 236619 7 None 849 647))
    (Wire 32 (Tap 236639 32 None 849 667)))
    (Cat (Wire 32 (Tap 236641 32 None 849 669))
    (Wire 1 (Tap 236620 1 None 849 648))))
    (Cat (Cat (Wire 1 (Tap 236621 1 None 849 649))
    (Wire 1 (Tap 236622 1 None 849 650)))
    (Cat (Wire 6 (Tap 236623 6 None 849 651))
    (Wire 1 (Tap 236630 1 None 849 658))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236618 1 None 849 646))
    (Wire 1 (Tap 236637 1 None 849 665)))
    (Cat (Wire 1 (Tap 236638 1 None 849 666))
    (Wire 1 (Tap 236640 1 None 849 668))))
    (Cat (Cat (Wire 1 (Tap 236631 1 None 849 659))
    (Wire 3 (Tap 236627 3 None 849 655)))
    (Cat (Wire 7 (Tap 236628 7 None 849 656))
    (Wire 32 (Tap 236629 32 None 849 657)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236616 5 None 849 644))
    (Wire 32 (Tap 236617 32 None 849 645)))
    (Cat (Wire 7 (Tap 236636 7 None 849 664))
    (Wire 6 (Tap 236643 6 None 849 671))))
    (Cat (Cat (Wire 1 (Tap 236642 1 None 849 670))
    (Wire 6 (Tap 236632 6 None 849 660)))
    (Cat (Wire 1 (Tap 236635 1 None 849 663))
    (Wire 5 (Tap 236633 5 None 849 661))))))).
Definition new1 := (Cat (Cat (Cat (Wire 32 (Tap 129980 32 None 348 133))
    (Wire 1 (Tap 129992 1 None 342 283)))
    (Cat (Wire 1 (Tap 130016 1 None 342 284))
    (Wire 32 (Tap 130040 32 None 338 160))))
    (Cat (Cat (Cat (Wire 7 (Tap 32688 165 (Some 158) 320 19))
    (Wire 32 (Tap 332099 32 None 650 806)))
    (Cat (Wire 32 (Tap 330864 32 None 650 824))
    (Zero 3)))
    (Cat (Cat (Wire 6 (Tap 32688 165 (Some 131) 320 19))
    (Wire 3 (Tap 32688 165 (Some 125) 320 19)))
    (Cat (Wire 82 (Tap 32688 165 (Some 38) 320 19))
    (Wire 26 (Tap 32688 165 (Some 0) 320 19)))))).
Definition old1 := (Cat (Cat (Cat (Cat (Wire 32 (Tap 236663 32 None 849 691))
    (Wire 1 (Tap 236655 1 None 849 683)))
    (Cat (Wire 1 (Tap 236653 1 None 849 681))
    (Wire 32 (Tap 236654 32 None 849 682))))
    (Cat (Cat (Cat (Wire 7 (Tap 236648 7 None 849 676))
    (Wire 32 (Tap 236668 32 None 849 696)))
    (Cat (Wire 32 (Tap 236670 32 None 849 698))
    (Wire 1 (Tap 236649 1 None 849 677))))
    (Cat (Cat (Wire 1 (Tap 236650 1 None 849 678))
    (Wire 1 (Tap 236651 1 None 849 679)))
    (Cat (Wire 6 (Tap 236652 6 None 849 680))
    (Wire 1 (Tap 236659 1 None 849 687))))))
    (Cat (Cat (Cat (Cat (Wire 1 (Tap 236647 1 None 849 675))
    (Wire 1 (Tap 236666 1 None 849 694)))
    (Cat (Wire 1 (Tap 236667 1 None 849 695))
    (Wire 1 (Tap 236669 1 None 849 697))))
    (Cat (Cat (Wire 1 (Tap 236660 1 None 849 688))
    (Wire 3 (Tap 236656 3 None 849 684)))
    (Cat (Wire 7 (Tap 236657 7 None 849 685))
    (Wire 32 (Tap 236658 32 None 849 686)))))
    (Cat (Cat (Cat (Wire 5 (Tap 236645 5 None 849 673))
    (Wire 32 (Tap 236646 32 None 849 674)))
    (Cat (Wire 7 (Tap 236665 7 None 849 693))
    (Wire 6 (Tap 236672 6 None 849 700))))
    (Cat (Cat (Wire 1 (Tap 236671 1 None 849 699))
    (Wire 6 (Tap 236661 6 None 849 689)))
    (Cat (Wire 1 (Tap 236664 1 None 849 692))
    (Wire 5 (Tap 236662 5 None 849 690))))))).

Definition fresh (l:bool) := if l then new1 else new0.
Definition held (l:bool) := if l then old1 else old0.
Definition packet (l:bool) := if l then 53180 else 53158.
Definition channel (l:bool) := if l then 32688 else 32599.
Definition source st l := bitSlice (word st (channel l)) 19 26.
Lemma ready l : valid (fresh l) /\ valid (held l).
Proof. destruct l;vm_compute;repeat constructor;discriminate. Qed.
Lemma fresh_width l : width (fresh l)=257.
Proof. destruct l;reflexivity. Qed.
Lemma held_width l : width (held l)=257.
Proof. destruct l;reflexivity. Qed.
Lemma link_eq (l:bool) :
  row_at cells 651 (if l then 546%nat else 545%nat)=
    Some (assignment (packet l) 257 (VExprCond (node (issued l)) (expr (fresh l)) (expr (held l)))).
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma nested x : bitSlice (bitSlice x 0 26) 19 26=bitSlice x 19 26.
Proof.
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r.
  change ((x mod 67108864 / 524288) mod 128 = x / 524288 mod 128).
  rewrite (Z.mod_eq x 67108864) by lia.
  replace (x-67108864*(x/67108864)) with (x + (-128*(x/67108864))*524288) by ring.
  rewrite Z.div_add by lia.
  replace (-128*(x/67108864)) with ((-(x/67108864))*128) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Definition base (l:bool) := if l then Tap 32688 165 (Some 0) 320 19 else Tap 32599 165 (Some 0) 296 64.
Lemma issued_tag d st l : observed d st -> flag st (issued l)=true ->
  bitSlice (word st (packet l)) 19 26 = source st l.
Proof.
  intros H Y. destruct (ready l) as [A B].
  pose proof (evaluate d st _ H A) as U. rewrite fresh_width in U.
  pose proof (evaluate d st _ H B) as V. rewrite held_width in V.
  assert (T:PhysicalGuard.read d st (issued l) true).
  { rewrite <- Y. apply (tap_bit d st H _ 510 (if l then 1137%nat else 1071%nat)).
    destruct l;vm_compute;auto. }
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ (link_eq l) ltac:(lia) T U V) as X.
  pose proof (slice d st _ 0 26 (Some (base l)) H A ltac:(lia) ltac:(lia)
    ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as C.
  change (bitSlice (val st (fresh l)) 0 26=read st 26 (Some (base l))) in C.
  unfold word at 1. rewrite (WbBase.observed_pin d st (packet l) 257 _ (proj2 X)).
  change (bitSlice (val st (fresh l)) 19 26=source st l).
  rewrite <- nested,C. destruct l;apply nested.
Qed.
End RobIssueData.
