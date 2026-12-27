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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalData HumaDutCsrWrite HumaDutWbRobPacket HumaDutWbRob.
Module StqFastTypeQBFwdReady.
Import ExMulWinner StatusBits ExMulMask.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma clear0 : flag st 52753=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52754) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236559 32 None 849 587) (L 52747 59 113) (L 52748 100 105)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52749 105 895 236994 52748 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52752 110 375 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52753 296 93 52750 52752 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52750 295 37 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236559) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236559 32 849 587 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52754 23 729 _ _
    (CsrNormalData.clear_bits d st (node 236559) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma clear1 : flag st 52804=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52805) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236733 32 None 849 761) (L 52798 59 116) (L 52799 100 108)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52800 105 898 236994 52799 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52803 110 378 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52804 296 96 52801 52803 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52801 295 40 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236733) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236733 32 849 761 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52805 23 732 _ _
    (CsrNormalData.clear_bits d st (node 236733) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma clear2 : flag st 52840=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52841) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236791 32 None 849 819) (L 52834 59 118) (L 52835 100 110)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52836 105 900 236994 52835 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52839 110 380 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52840 296 98 52837 52839 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52837 295 42 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236791) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236791 32 849 819 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52841 23 734 _ _
    (CsrNormalData.clear_bits d st (node 236791) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma clear3 : flag st 52877=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52878) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236849 32 None 849 877) (L 52870 59 120) (L 52871 100 112)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52872 106 0 236994 52871 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52876 110 382 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52877 296 100 52873 52876 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52873 295 44 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236849) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236849 32 849 877 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52878 23 736 _ _
    (CsrNormalData.clear_bits d st (node 236849) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma clear4 : flag st 52898=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52899) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236878 32 None 849 906) (L 52892 59 121) (L 52893 100 113)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52894 106 1 236994 52893 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52897 110 383 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52898 296 101 52895 52897 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52895 295 45 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236878) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236878 32 849 906 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52899 23 737 _ _
    (CsrNormalData.clear_bits d st (node 236878) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
Lemma clear5 : flag st 52919=true -> 
 negb (flag st 236994 && negb (Z.land (word st 52920) (word st 165934)=?0))=true.
Proof.
 intro V.
 pose proof (ArbKill.conflict _ _ H (Tap 236269 32 None 849 297) (L 52913 59 122) (L 52914 100 114)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as X.
 pose proof (CsrIrq.land _ _ H 52915 106 2 236994 52914 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) X) as Y.
 pose proof (ArbKill.invert _ _ H 52918 110 384 _ _ ltac:(vm_compute;reflexivity) Y) as Z.
 pose proof (CsrIrq.land _ _ H 52919 296 102 52916 52918 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52916 295 46 ltac:(vm_compute;auto)) Z) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ K) in V. apply andb_true_iff in V as [_ F].
 destruct (flag st 236994);[|reflexivity]. cbn [andb] in F |- *. rewrite negb_involutive,Z.eqb_eq in F |- *.
 change (Z.land (word st 236269) (word st 165934)=0) in F.
 pose proof (PhysicalPc.get _ _ H 236269 32 849 297 ltac:(vm_compute;auto)) as U.
 pose proof (PhysicalPc.get _ _ H 53181 32 5 881 ltac:(vm_compute;auto)) as W.
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H 52920 23 738 _ _
    (CsrNormalData.clear_bits d st (node 236269) (node 53181) _ _ U W) ltac:(vm_compute;reflexivity))) as M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st 53181)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
End Circuit.
End StqFastTypeQBFwdReady.
