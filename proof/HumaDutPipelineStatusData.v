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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutCsrPathInject.
From Huma Require Import HumaDutCsrPathStep HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusOther HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineStatusPack HumaDutPipelineStatusWarl.
Import PipelineStatusPack PipelineStatusWarl.
Module PipelineStatusData.
Definition merge (m:bool) x y := if m then
 Z.lor (Z.land x 0xff81e615) (Z.land y 0x7e19ea)
 else Z.lor (Z.land x 0xfff39edd) (Z.land y 0xc6122).
Definition put m x y := fixup (merge m x y).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable m:bool.
Hypothesis A:word st 216475=(if m then 0x300 else 0x100).
Let x:=word st 232778.
Lemma small_mask y c:0<=y<2^5 -> Z.land y c=Z.land y (Z.land (Z.ones 5) c).
Proof. intro B. rewrite Z.land_assoc,Z.land_ones,(Z.mod_small _ _ B) by lia. reflexivity. Qed.
Lemma op0: word st 79380=put m x (word st 215200).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 76192 826 316 76426 76367 76389 76334 76329 76341
    826 457 826 456 826 594 826 458 826 714 826 824 826 459
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 76354 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X76192.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 76192 826 316 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writem_good d st H 215200 826 228 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y76192.
 rewrite Y76192 in X76192.
 pose proof (LoadLogic.mux d st H 79369 827 123 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X76192 (PhysicalPc.get d st H 74245 32 246 99 ltac:(vm_compute;auto))) as X79369.
 pose proof (assembled d st H 79123 826 317 79357 79246 79267 79215 79202 79220
    826 461 826 460 826 595 826 462 826 715 826 825 826 463
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 79233 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X79123.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 79123 826 317 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writes_good d st H 215200 826 228 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y79123.
 rewrite Y79123 in X79123.
 pose proof (LoadLogic.mux d st H 79380 827 265 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X79123 X79369) as X79380.
 pose proof (CsrWrite.same _ _ _ _ X79380) as R. rewrite A in R.
 destruct m;exact R.
Qed.
Lemma op1: word st 79458=put m x (word st 72787).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 78865 826 445 79098 78988 79009 78957 78943 78962
    826 586 826 585 826 710 826 587 826 820 827 119 826 588
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 78975 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X78865.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 78865 826 445 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writem_good d st H 72787 826 312 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y78865.
 rewrite Y78865 in X78865.
 pose proof (LoadLogic.mux d st H 79441 827 748 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X78865 (PhysicalPc.get d st H 79419 32 827 645 ltac:(vm_compute;auto))) as X79441.
 pose proof (assembled d st H 78607 826 444 78839 78729 78750 78697 78684 78702
    826 582 826 581 826 709 826 583 826 819 827 118 826 584
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 78715 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X78607.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 78607 826 444 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writes_good d st H 72787 826 312 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y78607.
 rewrite Y78607 in X78607.
 pose proof (LoadLogic.mux d st H 79458 827 851 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X78607 X79441) as X79458.
 pose proof (CsrWrite.same _ _ _ _ X79458) as R. rewrite A in R.
 destruct m;exact R.
Qed.
Lemma op2: word st 79548=put m x (word st 72736).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 78349 826 573 78582 78472 78493 78439 78434 78446
    826 704 826 703 826 818 826 705 827 117 827 261 826 706
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 78459 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X78349.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 78349 826 573 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writem_good d st H 72736 826 441 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y78349.
 rewrite Y78349 in X78349.
 pose proof (LoadLogic.mux d st H 79531 828 328 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X78349 (PhysicalPc.get d st H 79510 32 828 225 ltac:(vm_compute;auto))) as X79531.
 pose proof (assembled d st H 78091 826 572 78324 78214 78235 78198 78185 78201
    826 700 826 699 826 817 826 701 827 116 827 260 826 702
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 78205 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X78091.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 78091 826 572 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writes_good d st H 72736 826 441 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y78091.
 rewrite Y78091 in X78091.
 pose proof (LoadLogic.mux d st H 79548 828 432 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X78091 X79531) as X79548.
 pose proof (CsrWrite.same _ _ _ _ X79548) as R. rewrite A in R.
 destruct m;exact R.
Qed.
Lemma op3: word st 79623=put m x (word st 210259).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 77833 431 448 78066 77969 77975 77940 77927 77945
    433 646 433 645 436 939 433 647 440 578 444 4 433 648
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 77958 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X77833.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 77833 431 448 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writemi_good d st H)) ltac:(vm_compute;reflexivity))) as Y77833.
 rewrite Y77833 in X77833.
 pose proof (LoadLogic.mux d st H 79612 829 276 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X77833 (PhysicalPc.get d st H 79600 32 828 867 ltac:(vm_compute;auto))) as X79612.
 pose proof (assembled d st H 77575 431 447 77808 77713 77734 77682 77668 77687
    433 642 433 641 436 938 433 643 440 577 444 3 433 644
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 77700 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X77575.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 77575 431 447 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writesi_good d st H)) ltac:(vm_compute;reflexivity))) as Y77575.
 rewrite Y77575 in X77575.
 pose proof (LoadLogic.mux d st H 79623 829 852 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X77575 X79612) as X79623.
 pose proof (CsrWrite.same _ _ _ _ X79623) as R. rewrite A in R.
 pose proof (proj1 (good_tap _ _ H 5 (Tap 210259 5 None 427 708) ltac:(lia) ltac:(vm_compute;auto))) as I.
 change (0<=word st 210259<2^5) in I.
 unfold put,merge. rewrite (small_mask _ 0x7e19ea I),(small_mask _ 0xc6122 I).
 destruct m;exact R.
Qed.
Lemma op4: word st 79709=put m x (word st 72652).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 77317 820 510 77550 77455 77476 77423 77410 77428
    820 748 820 747 821 60 820 749 821 145 821 228 820 750
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 77441 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X77317.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 77317 820 510 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writem_good d st H 72652 820 347 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y77317.
 rewrite Y77317 in X77317.
 pose proof (LoadLogic.mux d st H 79688 831 364 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X77317 (PhysicalPc.get d st H 79671 32 831 88 ltac:(vm_compute;auto))) as X79688.
 pose proof (assembled d st H 77059 820 509 77292 77196 77218 77165 77152 77170
    820 744 820 743 821 59 820 745 821 144 821 227 820 746
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 77183 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X77059.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 77059 820 509 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writes_good d st H 72652 820 347 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y77059.
 rewrite Y77059 in X77059.
 pose proof (LoadLogic.mux d st H 79709 832 144 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X77059 X79688) as X79709.
 pose proof (CsrWrite.same _ _ _ _ X79709) as R. rewrite A in R.
 destruct m;exact R.
Qed.
Lemma op5: word st 79801=put m x (word st 72602).
Proof.
 pose proof (BankRef.choose d st H 79774 491 99 0x300 ltac:(vm_compute;reflexivity) ltac:(lia)) as G.
 pose proof (BankRef.choose d st H 79792 491 100 0x100 ltac:(vm_compute;reflexivity) ltac:(lia)) as F.
 pose proof (assembled d st H 76803 820 499 77038 76937 76958 76905 76892 76910
    820 738 820 737 821 58 820 739 821 143 821 226 820 740
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 76924 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X76803.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 76803 820 499 _ _
   (set_bits d st _ _ _ _ (keepm_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writem_good d st H 72602 820 346 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y76803.
 rewrite Y76803 in X76803.
 pose proof (LoadLogic.mux d st H 79779 833 268 32 79774
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G X76803 (PhysicalPc.get d st H 79761 32 833 158 ltac:(vm_compute;auto))) as X79779.
 pose proof (assembled d st H 76559 820 498 76790 76680 76701 76649 76636 76654
    820 734 820 733 821 57 820 735 821 142 821 225 820 736
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 76667 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X76559.
 pose proof (CsrWrite.same _ _ _ _ (wiring32 d st H 76559 820 498 _ _
   (set_bits d st _ _ _ _ (keeps_good d st H 232778 846 812 ltac:(vm_compute;auto)) (writes_good d st H 72602 820 346 ltac:(vm_compute;auto))) ltac:(vm_compute;reflexivity))) as Y76559.
 rewrite Y76559 in X76559.
 pose proof (LoadLogic.mux d st H 79801 833 374 32 79792
   _ _ _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) F X76559 X79779) as X79801.
 pose proof (CsrWrite.same _ _ _ _ X79801) as R. rewrite A in R.
 destruct m;exact R.
Qed.
Lemma value : BankRef.asserted st=true ->
 CsrNormalStatus.candidate st=put m x (modify st).
Proof.
 destruct (CsrNormalData.form d st H) as (R&Q&I&C).
 unfold modify. rewrite <-R,<-Q,<-I,<-C.
 unfold CsrNormalStatus.candidate,BankRef.asserted.
 destruct (clears_i st);[intros;exact op5|].
 destruct (modifies st 24691);[intros;exact op4|].
 destruct (writes_i st);[intros;exact op3|].
 destruct (modifies st 12403);[intros;exact op2|].
 destruct (modifies st 8307);[intros;exact op1|].
 destruct (CsrCommands.writes st);[intros;exact op0|discriminate].
Qed.
End Circuit.
End PipelineStatusData.
