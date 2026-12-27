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
From Huma Require Import HumaDutPtwNextDrob HumaDutStqWrite.
Module PtwDrobRead.
Import PtwDrob Select.
Definition bank q:=nth (Z.to_nat q) [232444;232483;232494;232505;232516;232527;232538;232549;232560;232571;232455;232466;232475;232476;232477;232478;232479;232480;232481;232482;232484;232485;232486;232487;232488;232489;232490;232491;232492;232493;232495;232496;232497;232498;232499;232500;232501;232502;232503;232504;232506;232507;232508;232509;232510;232511;232512;232513;232514;232515;232517;232518;232519;232520;232521;232522;232523;232524;232525;232526;232528;232529;232530;232531;232532;232533;232534;232535;232536;232537;232539;232540;232541;232542;232543;232544;232545;232546;232547;232548;232550;232551;232552;232553;232554;232555;232556;232557;232558;232559;232561;232562;232563;232564;232565;232566;232567;232568;232569;232570;232445;232446;232447;232448;232449;232450;232451;232452;232453;232454;232456;232457;232458;232459;232460;232461;232462;232463;232464;232465;232467;232468;232469;232470;232471;232472;232473;232474] 0.
Definition gate i:=nth i [(L 199106 225 4);(L 199267 228 4);(L 199430 231 4);(L 199591 234 4);(L 199752 237 4);(L 199914 240 4);(L 200077 243 4);(L 200238 246 5)] (L 0 0 0).
Definition same st i:=flag st (id (gate i)).
Definition data i:=nth i [(L 199151 250 252);(L 199313 250 269);(L 199475 250 286);(L 199636 250 303);(L 199797 250 320);(L 199959 250 337);(L 200122 250 354);(L 200283 250 371)] (L 0 0 0).
Lemma routing i : (i<8)%nat ->
  atwidth (gate i) 1 /\ atwidth (data i) 130 /\ id (data i) = report i /\
  row_at cells 251 (114+29*i) = Some (assignment (WalkNext.packet i) 130
  (VExprCond (op (gate i)) (op (data i)) (RV.lit 130 0))).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma layout q : 0 <= q < 128 ->
  ArbBus.field array ((127-q)*130) 130 =Some (Some (pin (bank q))).
Proof.
  intros H. replace q with (Z.of_nat (Z.to_nat q)) by lia.
  assert (B : (Z.to_nat q < 128)%nat) by lia.
  remember (Z.to_nat q) as i. do 128 (destruct i;[vm_compute;reflexivity|]). lia.
Qed.
Local Opaque array.
Lemma part x o : 0<=o -> 0<=x<2^16640 ->
  Z.shiftr (x mod 2^16640) o mod 2^130 = StqWrite.cut x o 130.
Proof.
 intros O V. rewrite (Z.mod_small _ _ V). unfold StqWrite.cut.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite <- Z.shiftr_div_pow2 by lia.
 replace (o+130-o) with 130 by lia. reflexivity.
Qed.
Lemma read d st q : observed d st -> 0 <= q < 128 -> item st q = word st (bank q).
Proof.
  intros H Q. pose proof (ArbBus.slice d st array ((127-q)*130) 130 _ H registers
    ltac:(lia) ltac:(lia) ltac:(rewrite total;lia) (layout _ Q)) as F.
  pose proof (proj1 (ArbBus.evaluate _ _ _ H registers)) as V. rewrite total in V.
  unfold item. exact (eq_trans (part _ ((127-q)*130) ltac:(lia) V) F).
Qed.
Theorem delivered start env snapshots j i : DutTrace.legal start env snapshots j ->
  (i<8)%nat -> let st := fst (snapshots j) in same st i=true ->
  WalkNext.data st i = word st (bank (robno st i)).
Proof.
  intros L I st S. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H.
  destruct (routing _ I) as (G & D & R & M).
  pose proof (tap_bit _ _ H _ _ _ G) as T. unfold same in S. rewrite S in T.
  pose proof (PhysicalPc.get _ _ H _ _ _ _ D) as Y.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ 0 M ltac:(lia) T Y
    ltac:(split;[lia|reflexivity])) as A.
  destruct (PtwDrob.on_trace _ _ _ _ _ L I) as [Q E]. fold st in Q,E.
  unfold WalkNext.data. rewrite <- (read _ _ _ H Q),<- E,<- R.
  exact (MatchFtqBus.same _ _ _ _ _ A).
Qed.
End PtwDrobRead.
