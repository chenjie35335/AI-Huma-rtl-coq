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
From Huma Require Import HumaDutPtwNextDrobStep HumaDutPtwNextAligned.
Module PtwDport.
Import Select.
Record port:=Port {result:link; enabled:link; intermediate:link; direct:link; unused:link;
  bypass:link; cached:link}.
Definition channels:=[
  Port (L 340965 817 980) (L 199282 565 130) (L 340964 817 816) (L 340963 817 733) (L 386470 10 1384) (L 199988 642 896) (L 340752 817 651);
  Port (L 340748 821 940) (L 25004 566 102) (L 340747 821 830) (L 340746 821 719) (L 386327 10 1241) (L 25580 781 330) (L 340535 821 609);
  Port (L 340532 825 694) (L 79316 566 516) (L 340531 825 619) (L 340530 825 544) (L 386191 10 1105) (L 79914 787 57) (L 340321 825 468);
  Port (L 340317 828 793) (L 119368 566 933) (L 340316 828 682) (L 340315 828 573) (L 386058 10 972) (L 119979 793 582) (L 340105 828 463);
  Port (L 340102 838 327) (L 162337 514 282) (L 340101 838 156) (L 340100 837 662) (L 385928 10 842) (L 162834 800 387) (L 339891 837 289);
  Port (L 339888 842 590) (L 194420 515 3) (L 339887 842 553) (L 339886 842 516) (L 385798 10 712) (L 194908 804 430) (L 339676 842 479);
  Port (L 339673 844 87) (L 204382 516 3) (L 339672 844 53) (L 339671 844 19) (L 385669 10 583) (L 204449 807 233) (L 339456 843 1031)].
Definition valid c:=
 atwidth (enabled c) 1 /\ atwidth (bypass c) 1 /\ atwidth (cached c) 130 /\
 input_at (id (unused c)) (ReadZero.page (unused c)) (idx (unused c)) /\
 drives (direct c) 130 (VExprCond (op (bypass c)) (node 232809) (op (cached c))) /\
 drives (intermediate c) 130 (VExprCond (op (enabled c)) (op (direct c)) (op (unused c))) /\
 drives (result c) 130 (VExprCond (op (enabled c)) (op (intermediate c)) (RV.lit 130 0)).
Lemma wiring : Forall valid channels.
Proof. do 7 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition payload st c:= if flag st (id (bypass c))
  then PtwAligned.packet st false else word st (id (cached c)).
Lemma drive d st c : observed d st -> routed d st -> In c channels ->
 flag st (id (enabled c))=true -> word st (id (result c)) = payload st c.
Proof.
 intros H U I N. destruct (proj1 (Forall_forall _ _) wiring c I) as (A & B & C & F & D & M & O).
 pose proof (tap_bit _ _ H _ _ _ A) as G. rewrite N in G.
 pose proof (tap_bit _ _ H _ _ _ B) as E.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ C) as X.
 pose proof (PhysicalPc.get _ _ H 232809 130 846 843 ltac:(vm_compute;auto)) as Y.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) E Y X) as T.
 change (good d st 130 (op (direct c)) (payload st c)) in T.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) (proj1 T) G (proj2 T) (U _ _ _ F)) as V.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ 0 O ltac:(lia) G (conj (proj1 T) V)
   ltac:(split;[lia|reflexivity])) as R.
 exact (MatchFtqBus.same _ _ _ _ _ R).
Qed.
End PtwDport.
