From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbPort.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepLoadTlbMap
 HumaDutNpcDeepLoadTlbChannel HumaDutPtwNextAligned HumaDutPtwNextResult HumaDutMatchDiagTrace
 HumaWalkChecker.
From Huma Require Import HumaDutNpcDeepLoadTlbPte HumaDutNpcDeepStaTlbFill
 HumaDutNpcDeepLoadTlbResident HumaDutPtwNextDport HumaDutMatchPath HumaDutReadZero HumaDutPtwNextValid.
Module NpcDeepLoadTlbRefill.
Import NpcDeepLoadTlbSv32 NpcDeepLoadTlbMap NpcDeepLoadTlbChannel.
Definition stored st i:=flag st (ReadZero.id(PtwDport.bypass(channel i)))=false.
Definition payload st i z:=
 let r:=bitSlice z 65 97 in let y:=bitSlice z 0 32 in
 let d:=HumaWalkChecker.dut_descend r in
 level st i=negb d /\ page st i=bitSlice (if d then y else r) 10 30 /\
 upper st i=bitSlice (if d then y else r) 20 30.
Lemma upper_cached st i:cached st i=true -> upper st i=bitSlice (page st i) 10 20.
Proof.
 intro K. unfold upper,pte,lo,page. rewrite K. apply Z.bits_inj'. intros n N.
 change (Z.testbit (bitSlice (word st (xlat i)) 18 (18+10)) n=
 Z.testbit (bitSlice (bitSlice (word st (xlat i)) 8 (8+20)) 10 (10+10)) n).
 rewrite !MatchDiagTrace.slice_bits by lia. destruct (n<?0) eqn:H;[reflexivity|].
 destruct (10<=?n) eqn:Y;[reflexivity|]. apply Z.leb_gt in Y.
 rewrite (proj2 (Z.ltb_ge (n+10) 0) ltac:(lia)),(proj2 (Z.leb_gt 20 (n+10)) ltac:(lia)).
 replace (n+10+8) with (n+18) by lia. reflexivity.
Qed.
Lemma actual init env s u st i:DutTrace.legal init env s (S u) ->
 let f:=fst(s(S u)) in PtwValid.ready f PtwValid.data_c=true -> flag f 271550=false ->
 cached st i=true ->
 bitSlice (word st (xlat i)) 28 29=word f 271553 ->
 bitSlice (word st (xlat i)) 8 28=word f 271552 ->
 payload st i (PtwAligned.packet f false).
Proof.
 intros L f R Q K A C.
 destruct (PtwResult.response_spec _ _ _ _ false L R) as [[_ [T _]]|[_ [_ [P [_ Y]]]]].
 { change (word f 271550=1) in T. unfold flag in Q. rewrite T in Q. discriminate Q. }
 set (z:=PtwAligned.packet f false) in *.
 destruct (PtwAligned.aligned _ _ _ _ false L R) as (_&_&B&_).
 change (bitSlice z 64 65=Z.b2z (HumaWalkChecker.dut_descend (bitSlice z 65 97))) in B.
 change (word f 271552=bitSlice (PtwResult.final_pte z) 10 30) in P.
 change (word f 271553=Z.b2z (PtwResult.upper z)) in Y.
 unfold payload. cbv zeta. rewrite upper_cached by assumption. unfold level,page.
 rewrite K,A,C,P,Y,NpcDeepLoadTlbPte.page_10. unfold PtwResult.final_pte,PtwResult.upper.
 rewrite B. destruct (HumaWalkChecker.dut_descend (bitSlice z 65 97));repeat split;reflexivity.
Qed.
Theorem from_table init env s j i:DutTrace.legal init env s j -> (0<j)%nat -> (i<4)%nat ->
 let st:=fst(s j) in NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 cached st i=true -> stored st i -> payload st i (record st i).
Proof.
 intros L J I st V M K B.
 destruct (NpcDeepLoadTlbResident.snapshot _ _ _ _ i L J I V M K B) as (q&u&_&[T [W _]]&R&X&Y&A).
 destruct u as [|u];[lia|]. pose proof (MatchPath.earlier _ _ _ _ (S u) L ltac:(lia)) as E.
 destruct (NpcDeepStaTlbFill.written _ _ _ _ _ E R W) as (G&F&L0&P).
 rewrite L0 in X. rewrite P in Y. unfold st. rewrite A. exact (actual _ _ _ _ _ _ E G F K X Y).
Qed.
End NpcDeepLoadTlbRefill.
