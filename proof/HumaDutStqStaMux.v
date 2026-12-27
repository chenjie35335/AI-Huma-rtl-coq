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
From Huma Require Import HumaDutLoadAddress HumaDutStqDataRows HumaDutStqDataMux
  HumaDutStqDataMatch HumaDutStqDataHit HumaDutStqStaRows HumaDutStqStaMatch
  HumaDutStqStaPort0 HumaDutStqStaPort1 HumaDutStqStaPort2.
Import StqDataRows StqStaRows LoadLogic.
Module StqStaMux.
Local Opaque StqUpdate.all tab StqStaMatch.paths.
Definition val st k := word st (id k).
Definition packed st s :=
  let a:=src s in
  parts
    (parts (parts (val st (valid_id a)) (val st (slot_id a)) 1 6)
      (parts (val st (rob_id a)) (val st (phase_id a)) 7 1) 7 8)
    (parts (parts (val st (operand_id a)) (val st (ticket s)) 32 7)
      (parts (val st (func s)) (val st (atomic s)) 3 1) 39 4) 15 43.
Lemma info st s : cut (packed st s) 1 3 = val st (func s) mod 8.
Proof.
  unfold packed. do 3 (rewrite cut_split by lia;cbn [Z.ltb]). apply cut_zero;lia.
Qed.
Lemma address st s : cut (packed st s) 11 32 = val st (operand_id (src s)) mod 2^32.
Proof.
  unfold packed. do 3 (rewrite cut_split by lia;cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont]).
  apply cut_zero;lia.
Qed.
Definition hit st q s := HumaStore.sd_hit q (StqDataHit.rob st q) (StqDataHit.phase st q)
  (StqDataHit.source_std st (src s)).
Definition winner st q :=
  if hit st q s2 then Some s2 else if hit st q s1 then Some s1
  else if hit st q s0 then Some s0 else None.
Definition packet st q := match winner st q with Some s => packed st s | None => 0 end.
Definition active st q := match winner st q with Some s => true | None => false end.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma source_ok s : well s -> G 58 (expr s) (packed st s).
Proof.
  intros [(V & S & R & F & X) [T [Y Z]]]. unfold expr,packed,val.
  apply (LoadAddress.combine _ _ 15 43);try lia.
  - apply (LoadAddress.combine _ _ 7 8);try lia.
    + apply (LoadAddress.combine _ _ 1 6);try lia;apply full;try assumption;lia.
    + apply (LoadAddress.combine _ _ 7 1);try lia;apply full;try assumption;lia.
  - apply (LoadAddress.combine _ _ 39 4);try lia.
    + apply (LoadAddress.combine _ _ 32 7);try lia;apply full;try assumption;lia.
    + apply (LoadAddress.combine _ _ 3 1);try lia;apply full;try assumption;lia.
Qed.
Lemma execute q : 0<=q<64 ->
  flag_of st (sta (port_at q)) = active st q /\
  word st (id (sta_payload (port_at q))) = packet st q.
Proof.
  intro Q. set (t:=gates q). set (u:=port_at q).
  destruct (StqStaRows.valid _ Q) as (X & Y & Z & R & P & M & N).
  fold t u in X,Y,Z,R,P,M,N.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B1.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  pose proof (StqDataMux.reduce _ _ H _ _ _ _ _ A B1 C R) as E.
  destruct StqStaRows.ok as [S0 [S1 S2]].
  assert (O : G 58 (RV.lit 58 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (source_ok _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B1 (source_ok _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (source_ok _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D.
  unfold active,packet,winner,hit. rewrite E,D.
  rewrite (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S0) X (StqStaMatch.from_list _ _ _ _ StqStaPort0.holds Q)),
    (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S1) Y (StqStaMatch.from_list _ _ _ _ StqStaPort1.holds Q)),
    (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S2) Z (StqStaMatch.from_list _ _ _ _ StqStaPort2.holds Q)).
  fold (hit st q s2) (hit st q s1) (hit st q s0).
  destruct (hit st q s2),(hit st q s1),(hit st q s0);split;reflexivity.
Qed.
End Run.
End StqStaMux.
