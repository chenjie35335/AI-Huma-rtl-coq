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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutCsrPathAccess HumaDutCsrPathLookup HumaDutCsrPathField HumaDutCsrCommands HumaDutCsrNormalRequest HumaDutReadTree15.
Module CsrPathPermit.
Import CsrPathAccess CsrPathLookup LoadDecode ReadTree ReadRoute CsrCommands.
Local Opaque supported.
Local Transparent LoadLogic.hit.
Definition deny a m q r := (m <? limit a) || r || virtual a m q || debug a || negb (supported a).
Definition permitted a m q := supported a && negb (deny a m q (ro a)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Let x:=word st 209152.
Let a:=word st 216475.
Let m:=word st 232776.
Let q:=word st 232778.
Let z:=negb (word st 210259=?0).
Lemma operand : PhysicalGuard.active st -> accepted st=true -> CsrPathField.kind x ->
 word st 210259=bitSlice x 15 20.
Proof.
 intros A W K. unfold CsrPathField.kind,x in K. rewrite <- LoadHistory.canonical in K.
 destruct (in_dec Z.eq_dec (decode st mod 2^32) [20595;24691;28787]) as [L|L].
 { exact (CsrNormalImmediate.immediate _ _ H A W L). }
 assert (E:In (decode st mod 2^32) [4211;8307;12403]) by (cbn [In] in *;tauto).
 destruct A as [A _]. unfold accepted in W.
 apply andb_true_iff in W as [I V]. apply negb_true_iff in I.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  assert (Sel : B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).

 rewrite V in OK. rewrite I in IRQ.
 pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209438.
 pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209427.
 pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209426.

    pose proof (good_tap _ _ H 5 Decode15.field ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate)) as T.
    pose proof (ReadTree.select _ _ H _ _ _ Decode15.projection_rows T) as G.

    assert (J:any st (tests Decode15.selectors)=true).
    { apply existsb_exists. destruct E as [E|[E|[E|[]]]].
      - exists 209438. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209438). unfold LoadLogic.hit. now rewrite <-E,Z.eqb_refl.
      - exists 209427. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209427). unfold LoadLogic.hit. now rewrite <-E,Z.eqb_refl.
      - exists 209426. split;[vm_compute;auto 12|].
        rewrite (ReadRoute.bit_value _ _ _ _ B209426). unfold LoadLogic.hit. now rewrite <-E,Z.eqb_refl. }
    rewrite J in G.
    pose proof (finish _ _ _ _ (wrap _ _ H 210259 210243 210257 210236 419 82 424 7 427 708 _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      OK Sel IRQ G)) as Y.
    unfold word. now rewrite (proj2 Y).
Qed.
Lemma gates :
 flag st 223308=supported a /\ flag st 90726=z /\
 flag st 96088=negb (deny a m q (ro a)) /\ flag st 223394=deny a m q (ro a) /\
 flag st 98697=negb (deny a m q (ro a && z)) /\ flag st 223326=deny a m q (ro a && z).
Proof.
 pose proof (recognized _ _ H) as B223308.
 destruct (bits _ _ H) as (B216486&B216521&B216585&B216570).
 destruct (nonzero _ _ H) as [B90726 B216525].
 pose proof (gate_and d st H 216530 500 213 216521 216525 _ _ ltac:(vm_compute;reflexivity) B216521 B216525) as B216530.
 pose proof (gate_or d st H 216595 501 314 216486 216530 _ _ ltac:(vm_compute;reflexivity) B216486 B216530) as B216595.
 pose proof (gate_or d st H 216602 501 863 216595 216570 _ _ ltac:(vm_compute;reflexivity) B216595 B216570) as B216602.
 pose proof (gate_or d st H 216606 502 640 216602 216585 _ _ ltac:(vm_compute;reflexivity) B216602 B216585) as B216606.
 pose proof (gate_or d st H 223361 500 214 216486 216521 _ _ ltac:(vm_compute;reflexivity) B216486 B216521) as B223361.
 pose proof (gate_or d st H 223367 501 864 223361 216570 _ _ ltac:(vm_compute;reflexivity) B223361 B216570) as B223367.
 pose proof (gate_or d st H 223376 502 641 223367 216585 _ _ ltac:(vm_compute;reflexivity) B223367 B216585) as B223376.
 pose proof (gate_neg d st H 223387 819 416 223308 _ ltac:(vm_compute;reflexivity) B223308) as B223387.
 pose proof (gate_or d st H 223394 819 568 223376 223387 _ _ ltac:(vm_compute;reflexivity) B223376 B223387) as B223394.
 pose proof (gate_or d st H 223326 819 567 216606 223387 _ _ ltac:(vm_compute;reflexivity) B216606 B223387) as B223326.
 pose proof (gate_neg d st H 96088 819 719 223394 _ ltac:(vm_compute;reflexivity) B223394) as B96088.
 pose proof (gate_neg d st H 98697 819 718 223326 _ ltac:(vm_compute;reflexivity) B223326) as B98697.
 repeat apply conj.
 - exact (ReadRoute.bit_value _ _ _ _ B223308).
 - exact (ReadRoute.bit_value _ _ _ _ B90726).
 - exact (ReadRoute.bit_value _ _ _ _ B96088).
 - exact (ReadRoute.bit_value _ _ _ _ B223394).
 - exact (ReadRoute.bit_value _ _ _ _ B98697).
 - exact (ReadRoute.bit_value _ _ _ _ B223326).
Qed.
Lemma asserted : PhysicalGuard.active st -> accepted st=true -> CsrPathField.kind x ->
 BankRef.asserted st=permitted a m q && CsrNormalRequest.permits (LoadHistory.funct3 x) (bitSlice x 15 20).
Proof.
 intros A W K. pose proof (operand A W K) as Y.
 destruct gates as (G1&G2&G3&G4&G5&G6).
 destruct (CsrNormalImmediate.instruction _ K) as [O F].
 pose proof (LoadHistory.canonical st) as D. fold x in D. unfold LoadHistory.key in D. rewrite O in D.
 unfold BankRef.asserted,CsrCommands.writes,modifies,writes_i,clears_i,take,LoadLogic.hit,permitted,CsrNormalRequest.permits.
 rewrite G1,G2,G3,G4,G5,G6,D,<- Y. fold z.
 destruct F as [F|[F|[F|[F|[F|[F|[]]]]]]];rewrite <-F in D |- *.
 all: match type of D with _ = ?rhs => let b := (eval vm_compute in rhs) in change rhs with b in D |- * end.
 all: cbn [Z.eqb Pos.eqb andb orb];repeat rewrite orb_false_r.
 all: unfold z; destruct (word st 210259=?0);cbn [negb];rewrite ?andb_true_r,?andb_false_r;reflexivity.
Qed.
End Run.
End CsrPathPermit.
