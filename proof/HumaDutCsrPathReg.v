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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode HumaDutReadTree HumaDutReadTree15 HumaDutReadRoute.
From Huma Require Import HumaDutCsrCommands HumaDutBankRef HumaDutCsrNormalImmediate HumaDutLoadHistory.
Module CsrPathReg.
Import Bus LoadLogic LoadDecode ReadTree ReadRoute CsrCommands.
Definition register st := CsrCommands.writes st || modifies st 8307 || modifies st 12403.
Lemma form st : BankRef.asserted st=true -> (4 <=? LoadHistory.funct3 (word st 209152))=false ->
 register st=true.
Proof.
 intros T I. pose proof (CsrNormalImmediate.writes _ T) as K. pose proof (LoadHistory.canonical st) as D.
 rewrite D in K. destruct (CsrNormalImmediate.instruction _ K) as [O F].
 unfold LoadHistory.key in D. rewrite O in D.
 unfold register,BankRef.asserted,CsrCommands.writes,modifies,writes_i,clears_i,take,hit in T |- *.
 rewrite D in T |- *. destruct F as [F|[F|[F|[F|[F|[F|[]]]]]]];rewrite <-F in I,D,T |- *;try discriminate I.
 all: match type of D with _ = ?rhs => let a := (eval vm_compute in rhs) in change rhs with a in D,T |- * end.
 all: cbn [Z.eqb Pos.eqb andb orb] in T |- *.
 all: repeat rewrite orb_false_r in T;repeat rewrite orb_false_r;exact T.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma selects : PhysicalGuard.active st -> accepted st=true -> register st=true ->
 DutTrace.signal st 100671 1 1 /\ DutTrace.signal st 210259 5 (bitSlice (word st 209152) 15 20).
Proof.
 intros [A _] W E. unfold accepted in W.
 apply andb_true_iff in W as [I V]. apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (Sel : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).

 rewrite V in OK. rewrite I in IRQ.
 pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209438.
 pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209427.
 pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209426.
 unfold register,CsrCommands.writes,modifies,take in E.
 split.
 - pose proof (tap_bit _ _ H 74405 378 66 ltac:(vm_compute;auto)) as B74405.
  pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as B96088.
  pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as B98697.
  pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as B90726.
  pose proof (gate_or _ _ H 91126 819 869 96088 74405 _ _ ltac:(vm_compute;reflexivity) B96088 B74405) as B91126.
  pose proof (logic_mux _ _ H 91408 820 45 209438 91126 74405 _ _ _ ltac:(vm_compute;reflexivity) B209438 B91126 B74405) as B91408.
  pose proof (gate_or _ _ H 92258 820 196 90726 91408 _ _ ltac:(vm_compute;reflexivity) B90726 B91408) as B92258.
  pose proof (logic_mux _ _ H 92654 820 349 98697 92258 91408 _ _ _ ltac:(vm_compute;reflexivity) B98697 B92258 B91408) as B92654.
  pose proof (logic_mux _ _ H 92904 820 518 209427 92654 91408 _ _ _ ltac:(vm_compute;reflexivity) B209427 B92654 B91408) as B92904.
  pose proof (gate_or _ _ H 94011 820 753 90726 92904 _ _ ltac:(vm_compute;reflexivity) B90726 B92904) as B94011.
  pose proof (logic_mux _ _ H 94159 821 61 98697 94011 92904 _ _ _ ltac:(vm_compute;reflexivity) B98697 B94011 B92904) as B94159.
  pose proof (logic_mux _ _ H 94409 821 146 209426 94159 92904 _ _ _ ltac:(vm_compute;reflexivity) B209426 B94159 B92904) as B94409.

  assert (J0:B 94409 true).
  { revert E B94409.
    generalize (hit st 4211),(hit st 8307),(hit st 12403),(flag st 223308),(flag st 96088),
      (flag st 90726),(flag st 98697),(flag st 74405).
    intros [] [] [] [] [] [] [] [] X Y;first[discriminate X|exact Y]. }
  pose proof (gate_and _ _ H 99247 821 229 209125 94409 _ _ ltac:(vm_compute;reflexivity) OK J0) as G.
  pose proof (gate_and _ _ H 99839 821 307 104581 99247 _ _ ltac:(vm_compute;reflexivity) Sel G) as J.
  pose proof (gate_drop _ _ H 100671 821 385 208728 99839 _ _ ltac:(vm_compute;reflexivity) IRQ J) as R.
  exact (PhysicalGuard.field _ _ _ _ R).
  - pose proof (good_tap _ _ H 5 Decode15.field ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)) as T.
    pose proof (ReadTree.select _ _ H _ _ _ Decode15.projection_rows T) as G.

    assert (J:any st (tests Decode15.selectors)=true).
    { apply existsb_exists. rewrite !orb_true_iff in E. destruct E as [[E|E]|E].
      - exists 209438. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209438). rewrite !andb_true_iff in E. tauto.
      - exists 209427. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209427). rewrite !andb_true_iff in E. tauto.
      - exists 209426. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209426). rewrite !andb_true_iff in E. tauto. }
    rewrite J in G.
    exact (finish _ _ _ _ (wrap _ _ H 210259 210243 210257 210236 419 82 424 7 427 708 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      OK Sel IRQ G)).
Qed.
End Run.
End CsrPathReg.
