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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
Module SpecSnapshot.
Import StateNextMuxTree StateNextMap.
Definition addr:=L 236989 849 1017.
Definition tags:=[(L 256138 863%nat 56%nat);(L 256149 863%nat 67%nat);(L 256160 863%nat 78%nat);(L 256163 863%nat 81%nat);(L 256164 863%nat 82%nat);(L 256165 863%nat 83%nat);(L 256166 863%nat 84%nat);(L 256167 863%nat 85%nat);(L 256168 863%nat 86%nat);(L 256169 863%nat 87%nat);(L 256139 863%nat 57%nat);(L 256140 863%nat 58%nat);(L 256141 863%nat 59%nat);(L 256142 863%nat 60%nat);(L 256143 863%nat 61%nat);(L 256144 863%nat 62%nat);(L 256145 863%nat 63%nat);(L 256146 863%nat 64%nat);(L 256147 863%nat 65%nat);(L 256148 863%nat 66%nat);(L 256150 863%nat 68%nat);(L 256151 863%nat 69%nat);(L 256152 863%nat 70%nat);(L 256153 863%nat 71%nat);(L 256154 863%nat 72%nat);(L 256155 863%nat 73%nat);(L 256156 863%nat 74%nat);(L 256157 863%nat 75%nat);(L 256158 863%nat 76%nat);(L 256159 863%nat 77%nat);(L 256161 863%nat 79%nat);(L 256162 863%nat 80%nat)].
Definition slot k:=nth k tags (L 0 0 0).
Definition sel k:=match k with O=>not5 (op addr)|S _=>
 VExprBinOp VBinEq (op addr) (RV.lit 5 (Z.of_nat k)) end.
Definition dup w e:=join (2*w) w e e.
Definition mask e:=
 let m2:=dup 1 e in let m4:=dup 2 m2 in let m8:=dup 4 m4 in
 let m16:=dup 8 m8 in let m32:=dup 16 m16 in let m64:=dup 32 m32 in
 join 238 128 (join 110 64 (join 46 32 (join 14 8 (join 6 4 m2 m4) m8) m32) m64) (dup 64 m64).
Fixpoint wired f tr:=match tr with
| Leaf o s k => (k<32)%nat /\ WbRobMask.shape f (slot k) 238 /\
 WbRobMask.eqn_at f s 1 (sel k) /\
 WbRobMask.eqn_at f o 238 (land (op (slot k)) (mask (op s)))
| Join o x y=>WbRobMask.eqn_at f o 238 (VExprBinOp VBinBOr (op (root x)) (op (root y))) /\
 wired f x /\ wired f y end.
Lemma restore ps tr : wired (WbRobMask.cache ps) tr -> wired (row_at cells) tr.
Proof.
 induction tr as [o s k|o x X y Y];cbn [wired].
 - intros A. unfold WbRobMask.shape,WbRobMask.eqn_at in *. rewrite !WbRobMask.cache_ok in A. exact A.
 - intros (A & B & C). split;[|auto]. unfold WbRobMask.eqn_at in *. now rewrite WbRobMask.cache_ok in A.
Qed.
Fixpoint indices tr:=match tr with Leaf _ _ k=>[k] | Join _ x y=>indices x++indices y end.
Definition pages:=[14;60;61;62;100;106;110;116;119;122;125;129;132;133;156;158;160;161;162;168;190;191;193;196;197;198;217;221;246;249;250;253;266;267;268;863]%nat.
Definition path:=(Join (L 219842 268%nat 218%nat) (Join (L 219840 267%nat 796%nat) (Join (L 219837 266%nat 482%nat) (Join (L 219835 253%nat 17%nat) (Join (L 219833 250%nat 551%nat) (Join (L 219831 249%nat 17%nat) (Join (L 219829 246%nat 246%nat) (Join (L 219826 221%nat 816%nat) (Join (L 219824 217%nat 284%nat) (Join (L 219822 198%nat 226%nat) (Join (L 219820 197%nat 146%nat) (Join (L 219818 196%nat 128%nat) (Join (L 219815 193%nat 473%nat) (Join (L 219813 191%nat 176%nat) (Join (L 219811 190%nat 194%nat) (Join (L 219809 168%nat 40%nat) (Join (L 219807 162%nat 441%nat) (Join (L 219804 161%nat 548%nat) (Join (L 219802 160%nat 507%nat) (Join (L 219800 158%nat 110%nat) (Join (L 219798 156%nat 406%nat) (Join (L 219796 133%nat 689%nat) (Join (L 219793 132%nat 59%nat) (Join (L 219791 129%nat 1038%nat) (Join (L 219789 125%nat 131%nat) (Join (L 219787 122%nat 574%nat) (Join (L 219785 119%nat 515%nat) (Join (L 219782 116%nat 191%nat) (Join (L 219780 110%nat 398%nat) (Join (L 219778 106%nat 80%nat) (Join (L 219776 100%nat 192%nat) (Leaf (L 219774 60%nat 12%nat) (L 218553 14%nat 708%nat) 0) (Leaf (L 219775 60%nat 13%nat) (L 218589 14%nat 709%nat) 1)) (Leaf (L 219777 60%nat 14%nat) (L 218626 14%nat 710%nat) 2)) (Leaf (L 219779 60%nat 15%nat) (L 218662 14%nat 711%nat) 3)) (Leaf (L 219781 60%nat 16%nat) (L 218699 14%nat 712%nat) 4)) (Leaf (L 219784 60%nat 17%nat) (L 218735 14%nat 713%nat) 5)) (Leaf (L 219786 60%nat 18%nat) (L 218771 14%nat 714%nat) 6)) (Leaf (L 219788 60%nat 19%nat) (L 218807 14%nat 715%nat) 7)) (Leaf (L 219790 60%nat 20%nat) (L 218843 14%nat 716%nat) 8)) (Leaf (L 219792 61%nat 0%nat) (L 218879 14%nat 717%nat) 9)) (Leaf (L 219795 61%nat 1%nat) (L 218915 14%nat 718%nat) 10)) (Leaf (L 219797 61%nat 2%nat) (L 218951 14%nat 719%nat) 11)) (Leaf (L 219799 61%nat 3%nat) (L 218987 14%nat 720%nat) 12)) (Leaf (L 219801 61%nat 4%nat) (L 219023 14%nat 721%nat) 13)) (Leaf (L 219803 61%nat 5%nat) (L 219060 14%nat 722%nat) 14)) (Leaf (L 219806 61%nat 6%nat) (L 219096 14%nat 723%nat) 15)) (Leaf (L 219808 61%nat 7%nat) (L 219133 14%nat 724%nat) 16)) (Leaf (L 219810 61%nat 8%nat) (L 219173 14%nat 725%nat) 17)) (Leaf (L 219812 61%nat 9%nat) (L 219217 14%nat 726%nat) 18)) (Leaf (L 219814 61%nat 10%nat) (L 219260 14%nat 727%nat) 19)) (Leaf (L 219817 61%nat 11%nat) (L 219302 14%nat 728%nat) 20)) (Leaf (L 219819 62%nat 0%nat) (L 219344 14%nat 729%nat) 21)) (Leaf (L 219821 62%nat 1%nat) (L 219387 14%nat 730%nat) 22)) (Leaf (L 219823 62%nat 2%nat) (L 219430 14%nat 731%nat) 23)) (Leaf (L 219825 62%nat 3%nat) (L 219474 14%nat 732%nat) 24)) (Leaf (L 219828 62%nat 4%nat) (L 219516 14%nat 733%nat) 25)) (Leaf (L 219830 62%nat 5%nat) (L 219558 14%nat 734%nat) 26)) (Leaf (L 219832 62%nat 6%nat) (L 219600 14%nat 735%nat) 27)) (Leaf (L 219834 62%nat 7%nat) (L 219644 14%nat 736%nat) 28)) (Leaf (L 219836 62%nat 8%nat) (L 219687 14%nat 737%nat) 29)) (Leaf (L 219839 62%nat 9%nat) (L 219730 14%nat 738%nat) 30)) (Leaf (L 219841 62%nat 10%nat) (L 219772 14%nat 739%nat) 31)).
End SpecSnapshot.
