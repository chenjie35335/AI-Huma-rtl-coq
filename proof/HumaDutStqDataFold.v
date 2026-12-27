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
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutReadLanes HumaDutLoadCore.
From Huma Require Import HumaDutStqDataArch HumaDutCapture HumaDutCapture1 HumaDutDestTrace.
From Huma Require Import HumaDutStqDataGate.
Module StqDataFold.
Import StqDataGate.
Import Bus ReadZero StqDataArch StqDataGate.
Lemma wires h : (h<7)%nat ->
  atwidth (enable h) 1 /\ atwidth (addr h) 5 /\ atwidth (payload h) 32.
Proof. do 7 (destruct h;[intro;vm_compute;repeat constructor|]). lia. Qed.
Lemma ports st h : (h<7)%nat ->
  source st h wen = word st (id (enable h)) /\
  source st h rd_addr = word st (id (addr h)).
Proof. do 7 (destruct h;[intro;split;reflexivity|]). lia. Qed.
Definition hit prev h r := Dest.write prev h && (Dest.dest prev h mod 32 =? r).
Lemma compare d st h r g a :
  observed d st -> 0<=r<2^5 -> 0<=a<2^5 ->
  drives (eqrd g) 1 (eq5 h r) -> rd d st (id (addr h)) = value 5 a ->
  rd d st (id (eqrd g)) = value 1 (Z.b2z (a =? r)).
Proof.
  intros H R A T E. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold eq5,op,node,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z (a mod 2^5 =? r mod 2^5) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (a =? r))).
  rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ R).
  destruct (a =? r);reflexivity.
Qed.
Lemma step start env snapshots j h r g :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> (h<7)%nat -> 0<r<32 -> valid h r g ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in
  ReadLanes.bank_read st (S h) r =
    if hit prev h r then source st h rd_data else ReadLanes.bank_read st h r.
Proof.
  intros L R I A [(P & E & G & M) B] prev st.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (wires _ I) as [W [D T]]. destruct (ports st _ I) as [Y Z].
  destruct (B st) as [B0 B1]. rewrite B0,B1,(Prf.row st h) by lia.
  destruct (DestTrace.on_trace _ _ _ _ h (DutEdge.previous _ _ _ _ L) R ltac:(lia)) as [X U].
  pose proof (Capture.previous _ _ _ _ _ _ h L wen_ff) as W0.
  pose proof (Capture.previous _ _ _ _ _ _ h L rd_addr_ff) as D0.
  destruct (word_at _ _ _ _ H W) as [_ W1]. destruct (word_at _ _ _ _ H D) as [A1 D1].
  fold st in W1,D1,A1,W0,D0.
  rewrite <- Y,W0,U in W1. rewrite <- Z,D0,X in D1,A1.
  pose proof (compare _ _ h r g _ H ltac:(lia) A1 E D1) as C.
  pose proof (logical _ _ H _ _ _ _ _ G W1 C) as Q.
  pose proof (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ (hit prev h r) _ _ M
    ltac:(lia) Q (word_at _ _ _ _ H T) (word_at _ _ _ _ H P)) as V.
  destruct V as [_ V].
  change (rd d st (id (next g)) = value 32
    (if hit prev h r then word st (id (payload h)) else word st (id (prior g)))) in V.
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ M))) in V.
  cbn [RV.lhs assignment] in V. unfold word at 1. rewrite V. reflexivity.
Qed.
End StqDataFold.
