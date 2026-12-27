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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqStaTrRows HumaDutLoadAddress.
Import StqStaTrRows LoadLogic.
Module StqStaTrMux.
Local Opaque StqUpdate.all tab.
Definition packed st r :=
  parts (parts (word st (id (success r))) (word st (id (fault r))) 1 1)
    (parts (word st (id (address r))) (word st (id (io r))) 32 1) 2 33.
Lemma info st r : cut (packed st r) 1 32 = word st (id (address r)) mod 2^32.
Proof. unfold packed. do 2 (rewrite cut_split by lia;cbn [Z.ltb]). apply cut_zero;lia. Qed.
Lemma high st r : cut (packed st r) 34 1 = word st (id (success r)) mod 2.
Proof.
  unfold packed. do 2 (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
  apply cut_zero;lia.
Qed.
Definition pick st q :=
  let t:=gates q in if flag_of st (h2 t) then Some r2
  else if flag_of st (h1 t) then Some r1 else if flag_of st (h0 t) then Some r0 else None.
Definition translated st q :=
  match pick st q with
  | Some r => if flag_of st (success r) then Some (word st (id (address r)) mod 2^32) else None
  | None => None
  end.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma read_reply r : well r -> G 35 (expr r) (packed st r).
Proof.
  intros (A & B & C & D). unfold expr,packed.
  apply (LoadAddress.combine _ _ 2 33);try lia.
  - apply (LoadAddress.combine _ _ 1 1);try lia;apply full;try assumption;lia.
  - apply (LoadAddress.combine _ _ 32 1);try lia;apply full;try assumption;lia.
Qed.
Lemma enabled v p k (a:bool) :
  drives k 1 (allow v p) -> at_pin p 35 -> G 1 (ref v) (Z.b2z a) ->
  flag_of st k = (a && (grab st p 34 1 =? 1)).
Proof.
  intros K P [_ E].
  destruct (fragment _ _ H p 35 34 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) P) as [W V].
  assert (M : grab st p 34 1 = Z.b2z (grab st p 34 1 =? 1)).
  { change (0<=grab st p 34 1<2) in W. destruct (grab st p 34 1 =? 1) eqn:B.
    - apply Z.eqb_eq in B. exact B.
    - apply Z.eqb_neq in B. change (grab st p 34 1 = 0). lia. }
  rewrite M in V.
  assert (T:rd d st (id k) = value 1 (Z.b2z (a && (grab st p 34 1 =? 1)))).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,allow,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,V.
    rewrite E,V. destruct a,(grab st p 34 1 =? 1);reflexivity. }
  unfold flag_of,flag. rewrite (result _ _ H _ _ _ _ K T).
  destruct (a && (grab st p 34 1 =? 1));reflexivity.
Qed.
Lemma project r : well r ->
  (cut (packed st r) 34 1 =? 1) = flag_of st (success r).
Proof.
  intros [P _]. destruct (full _ _ H _ 1 ltac:(lia) P) as [A _].
  rewrite high,(Z.mod_small _ 2 A). reflexivity.
Qed.
Lemma exec q : 0<=q<64 ->
  let u:=port_at q in
  (if flag_of st (response u) then Some (grab st (response_payload u) 1 32) else None)
    = translated st q.
Proof.
  intros Q u. set (t:=gates q).
  destruct (StqStaTrRows.valid _ Q) as (X & Y & Z & K & L & V & P & M & N & R).
  fold t u in X,Y,Z,K,L,V,P,M,N,R.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  destruct StqStaTrRows.ok as [S0 [S1 S2]].
  assert (O : G 35 (RV.lit 35 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (read_reply _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B (read_reply _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (read_reply _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D.
  assert (O1:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  assert (T:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) A T O1) as V0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) B T V0) as V1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) C T V1) as V2.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P35 & _).
  assert (J:G 1 (ref (v2 t)) (Z.b2z (flag_of st (h2 t) || flag_of st (h1 t) || flag_of st (h0 t)))).
  { destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));exact V2. }
  rewrite (enabled _ _ _ _ R P35 J). unfold grab,translated,pick. fold t u. rewrite D.
  destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));cbn [orb andb];
    try rewrite (project _ S0); try rewrite (project _ S1);try rewrite (project _ S2);
    try rewrite info;reflexivity.
Qed.
End Run.
End StqStaTrMux.
