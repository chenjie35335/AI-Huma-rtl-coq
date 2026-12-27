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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
From Huma Require Import HumaDutMemReady HumaDutMemReadyFields HumaDutMemReadyLatest
  HumaDutMemReadyLoad HumaDutExLoadWitness HumaDutStq HumaDutContNextHistory.
Module MemReadyReport.
Import ExLoadTree ExLoadAudit ExLoadOrigin ExLoadWitness.
Definition pin l := Stq.Pin (id l) (ReadZero.page l) (ReadZero.idx l).
Definition sense b := ExLoadWidth.entry (meta b).
Record wires := Wires { seen0:link; checked:link; clean:link; done:link; same:link; index7:link }.
Definition cert b r :=
  atwidth (sense b) 185 /\ atwidth (index7 r) 7 /\ atwidth (seen0 r) 1 /\
  drives (checked r) 1 (VExprBinOp VBinLAnd (op (seen0 r)) (ExLoadWidth.sl (sense b) 102 1)) /\
  drives (clean r) 1 (VExprUniOp VUniNot (ExLoadWidth.sl (sense b) 68 1)) /\
  drives (done r) 1 (VExprBinOp VBinLAnd (op (checked r)) (op (clean r))) /\
  drives (same r) 1 (VExprBinOp VBinEq (ExLoadWidth.sl (sense b) 178 7) (op (index7 r))) /\
  drives (seen b) 1 (VExprBinOp VBinLAnd (op (done r)) (op (same r))).
Definition routed_op p := match act p with
  | Clear _ => True
  | Write b => exists r, cert b r /\ ExLoadMask.address (selector p)=ExLoadMux.direct (index7 r) 7
  end.
Lemma routes : Forall routed_op operations.
Proof.
  do 8 (constructor;[exact I|]).
  constructor. { exists (Wires (L 176947 837 236) (L 176948 837 610) (L 176949 502 509) (L 176950 838 118) (L 176951 503 29) (L 282507 502 505)). vm_compute;repeat constructor;discriminate. }
  constructor. { exists (Wires (L 176927 837 235) (L 176928 837 609) (L 176930 502 524) (L 176931 838 117) (L 176932 503 168) (L 282531 502 520)). vm_compute;repeat constructor;discriminate. }
  constructor. { exists (Wires (L 176908 837 234) (L 176909 837 608) (L 176910 502 539) (L 176911 838 116) (L 176912 503 307) (L 282557 502 535)). vm_compute;repeat constructor;discriminate. }
  constructor. { exists (Wires (L 176891 837 233) (L 176892 837 607) (L 176893 502 555) (L 176894 838 115) (L 176895 503 446) (L 282583 502 550)). vm_compute;repeat constructor;discriminate. }
  constructor.
Qed.
Definition mask st r := flag st (id (seen0 r)).
Definition entry_bit st b o := bitSlice (word st (id (sense b))) o (o+1) =? 1.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read_bit b o : atwidth (sense b) 185 -> 0<=o<185 ->
  ev d st (ExLoadWidth.sl (sense b) o 1)=value 1 (Z.b2z (entry_bit st b o)).
Proof.
  intros T A.
  destruct (MemReady.slice _ _ H (pin (sense b)) 185 o 1 T ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [N V].
  set (x:=bitSlice (word st (id (sense b))) o (o+1)).
  change (0<=x<2) in N.
  replace (Z.b2z (entry_bit st b o)) with x; [exact V|].
  unfold entry_bit. fold x. assert (x=0 \/ x=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma check b r : cert b r ->
  word st (id (seen b)) =
    Z.b2z (mask st r && entry_bit st b 102 && negb (entry_bit st b 68) &&
      (bitSlice (word st (id (sense b))) 178 (178+7) =? word st (id (index7 r)))).
Proof.
  intros (A & B & C & D & E & F & G & K).
  pose proof (MemReady.both _ _ H (pin (checked r)) _ _ _ _ D
    (tap_bit _ _ H _ _ _ C) (read_bit b 102 A ltac:(lia))) as X.
  pose proof (Stq.neg _ _ H (pin (clean r)) _ _ E (read_bit b 68 A ltac:(lia))) as Y.
  pose proof (MemReady.both _ _ H (pin (done r)) _ _ _ _ F X Y) as Z0.
  pose proof (MemReady.equal _ _ H (pin (same r)) _ _ _ _ _ G
    (MemReady.slice _ _ H (pin (sense b)) 185 178 7 A ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    (PhysicalPc.get _ _ H _ _ _ _ B)) as J.
  pose proof (MemReady.both _ _ H (pin (seen b)) _ _ _ _ K Z0 J) as W.
  exact (Stq.result _ _ H (pin (seen b)) _ _ _ K W).
Qed.
End Logic.
End MemReadyReport.
