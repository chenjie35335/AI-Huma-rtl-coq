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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDport HumaDutPtwNextDCache.
From Huma Require Import HumaDutPtwNextDCachePort0 HumaDutPtwNextDCachePort1 HumaDutPtwNextDCachePort2 HumaDutPtwNextDCachePort3 HumaDutPtwNextDCachePort4 HumaDutPtwNextDCachePort5 HumaDutPtwNextDCachePort6.
Module PtwDCacheRows.
Import PtwDrobCheck PtwDCache.
Definition table := PtwDCachePort0.table ++ PtwDCachePort1.table ++ PtwDCachePort2.table ++ PtwDCachePort3.table ++ PtwDCachePort4.table ++ PtwDCachePort5.table ++ PtwDCachePort6.table.
Lemma verified c m xs : In (c,m,xs) table -> valid cell ext c m xs=true.
Proof.
 unfold table. rewrite !in_app_iff. intros [A|[A|[A|[A|[A|[A|A]]]]]].
 - exact (PtwDCachePort0.verified _ _ _ A).
 - exact (PtwDCachePort1.verified _ _ _ A).
 - exact (PtwDCachePort2.verified _ _ _ A).
 - exact (PtwDCachePort3.verified _ _ _ A).
 - exact (PtwDCachePort4.verified _ _ _ A).
 - exact (PtwDCachePort5.verified _ _ _ A).
 - exact (PtwDCachePort6.verified _ _ _ A).
Qed.
End PtwDCacheRows.
