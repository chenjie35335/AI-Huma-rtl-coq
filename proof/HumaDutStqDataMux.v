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
From Huma Require Import HumaDutStqDataRows HumaDutLoadAddress.
Import StqDataRows LoadLogic.
Module StqDataMux.
Local Opaque StqUpdate.all stages_list.
Definition source_word st s := word st (id (operand_id s)).
Definition packed st s :=
  parts (word st (id (valid_id s)))
    (parts (parts (word st (id (slot_id s))) (word st (id (rob_id s))) 6 7)
      (parts (word st (id (phase_id s))) (source_word st s) 1 32) 13 33) 1 46.
Lemma payload st s : cut (packed st s) 0 32 = source_word st s mod 2^32.
Proof. unfold packed. do 3 (rewrite cut_split by lia;cbn [Z.ltb]). apply cut_zero. lia. Qed.
Definition winner st q :=
  let t := path q in
  if flag_of st (hit2 t) then Some src2 else if flag_of st (hit1 t) then Some src1
  else if flag_of st (hit0 t) then Some src0 else None.
Definition selected st q :=
  if flag_of st (alloc (port_at q)) then Some 0
  else option_map (fun s => source_word st s mod 2^32) (winner st q).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma read_source s : src_ok s -> G 47 (packet s) (packed st s).
Proof.
  intros (V & S & R & F & X). unfold packet,packed,source_word.
  apply (LoadAddress.combine _ _ 1 46);try lia.
  - apply full;try assumption;lia.
  - apply (LoadAddress.combine _ _ 13 33);try lia.
    + apply (LoadAddress.combine _ _ 6 7);try lia;apply full;try assumption;lia.
    + apply (LoadAddress.combine _ _ 1 32);try lia;apply full;try assumption;lia.
Qed.
Lemma reduce t p a b c :
  B (id (hit0 t)) a -> B (id (hit1 t)) b -> B (id (hit2 t)) c ->
  drives p 1 (seen t) -> flag_of st p = (c || b || a).
Proof.
  intros A B1 C R.
  assert (V : rd d st (id p) = value 1 (Z.b2z (c || b || a))).
  { apply (compute _ _ H _ _ _ _ _ _ R).
    unfold ev,seen,ref,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in A,B1,C. rewrite A,B1,C. destruct a,b,c;reflexivity. }
  unfold flag_of,flag. rewrite (result _ _ H _ _ _ _ R V).
  destruct (c || b || a);reflexivity.
Qed.
Lemma muxes q : 0 <= q < 64 -> data_in st (port_at q) = selected st q.
Proof.
  intro Q. set (t:=path q). set (u:=port_at q).
  destruct (StqDataRows.valid _ Q) as (X & Y & Z & R & P & M & N).
  fold t u in X,Y,Z,R,P,M,N.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B1.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  pose proof (reduce _ _ _ _ _ A B1 C R) as E.
  destruct sources as [S0 [S1 S2]].
  assert (O : G 47 (RV.lit 47 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (read_source _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B1 (read_source _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (read_source _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D.
  unfold data_in,selected,winner,grab. fold u t. rewrite E,D.
  destruct (flag_of st (alloc u));[reflexivity|].
  destruct (flag_of st (hit2 t)),(flag_of st (hit1 t)),(flag_of st (hit0 t));
    cbn [orb option_map];try rewrite payload;reflexivity.
Qed.
End Run.
End StqDataMux.
