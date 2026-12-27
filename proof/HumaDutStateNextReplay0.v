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
From Huma Require Import HumaDutStateNextPlan.
Import StateNextPlan.
Module StateNextReplay0.
Definition plans := [
  Plan 1 (L 234175 847 853) (L 358483 116 398) [
    Stage (L 173923 13 371) (L 173924 57 3) (L 358274 156 481);
    Stage (L 173921 13 339) (L 173922 56 413) (L 358275 133 768);
    Stage (L 173918 13 307) (L 173919 56 381) (L 358276 132 140);
    Stage (L 173916 13 275) (L 173917 56 349) (L 358277 130 51);
    Stage (L 173914 13 243) (L 173915 56 317) (L 358279 125 228);
    Stage (L 173911 13 211) (L 173912 56 285) (L 358280 122 682);
    Stage (L 173909 13 179) (L 173910 56 253) (L 358281 120 119);
    Stage (L 173907 13 147) (L 173908 56 221) (L 358282 116 395)] (L 173906 110 479);
  Plan 2 (L 234186 847 864) (L 358040 116 399) [
    Stage (L 173949 13 372) (L 173950 57 4) (L 357844 156 480);
    Stage (L 173947 13 340) (L 173948 56 414) (L 357845 133 767);
    Stage (L 173945 13 308) (L 173946 56 382) (L 357846 132 139);
    Stage (L 173943 13 276) (L 173944 56 350) (L 357847 130 50);
    Stage (L 173941 13 244) (L 173942 56 318) (L 357848 125 227);
    Stage (L 173939 13 212) (L 173940 56 286) (L 357849 122 681);
    Stage (L 173937 13 180) (L 173938 56 254) (L 357850 120 118);
    Stage (L 173935 13 148) (L 173936 56 222) (L 357851 116 394)] (L 173933 110 480);
  Plan 3 (L 234189 847 867) (L 357632 116 400) [
    Stage (L 173977 13 373) (L 173978 57 5) (L 357424 156 479);
    Stage (L 173975 13 341) (L 173976 56 415) (L 357425 133 766);
    Stage (L 173972 13 309) (L 173974 56 383) (L 357426 132 138);
    Stage (L 173970 13 277) (L 173971 56 351) (L 357427 130 49);
    Stage (L 173968 13 245) (L 173969 56 319) (L 357428 125 226);
    Stage (L 173966 13 213) (L 173967 56 287) (L 357430 122 680);
    Stage (L 173963 13 181) (L 173964 56 255) (L 357431 120 117);
    Stage (L 173961 13 149) (L 173962 56 223) (L 357432 116 393)] (L 173959 110 481);
  Plan 4 (L 234190 847 868) (L 357200 116 401) [
    Stage (L 174003 13 374) (L 174004 57 6) (L 357002 156 478);
    Stage (L 174001 13 342) (L 174002 56 416) (L 357003 133 765);
    Stage (L 173999 13 310) (L 174000 56 384) (L 357004 132 137);
    Stage (L 173996 13 278) (L 173997 56 352) (L 357005 130 48);
    Stage (L 173994 13 246) (L 173995 56 320) (L 357006 125 225);
    Stage (L 173992 13 214) (L 173993 56 288) (L 357007 122 679);
    Stage (L 173989 13 182) (L 173990 56 256) (L 357009 120 116);
    Stage (L 173987 13 150) (L 173988 56 224) (L 357010 116 392)] (L 173986 110 482)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay0.
