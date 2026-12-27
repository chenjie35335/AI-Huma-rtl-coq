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

From Huma Require Import HumaDutTrace HumaDutExLoadMux HumaDutStq HumaDutStqStaBare
 HumaDutStqStaRequest.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbPort.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbAlive
 HumaDutNpcDeepStaTlbLive HumaDutNpcDeepStaTlbChannel HumaDutPtwNextAligned HumaDutPtwNextResult
 HumaDutPtwNextTags HumaDutMatchDiagTrace HumaWalkChecker.
Module NpcDeepStaTlbPte.
Import NpcDeepStaTlbSv32 NpcDeepStaTlbMap.
Lemma page_0 x:bitSlice (bitSlice x 10 30) 0 20=bitSlice x 10 30.
Proof.
 rewrite bitSlice_alt by lia. unfold bitSlice'. change (bitSlice x 10 30/1 mod 2^20=bitSlice x 10 30).
 rewrite Z.div_1_r. apply Z.mod_small. exact (bitSlice_bounds 10 30 x).
Qed.
Lemma page_10 x:bitSlice (bitSlice x 10 30) 10 20=bitSlice x 20 30.
Proof.
 apply Z.bits_inj'. intros n N.
 change (Z.testbit (bitSlice (bitSlice x 10 (10+20)) 10 (10+10)) n=Z.testbit (bitSlice x 20 (20+10)) n).
 rewrite !MatchDiagTrace.slice_bits by lia. destruct (n<?0) eqn:H;[reflexivity|].
 destruct (10<=?n) eqn:Y;[reflexivity|]. apply Z.leb_gt in Y.
 rewrite (proj2 (Z.ltb_ge (n+10) 0) ltac:(lia)),(proj2 (Z.leb_gt 20 (n+10)) ltac:(lia)).
 replace (n+10+10) with (n+20) by lia. reflexivity.
Qed.
Definition carries st i z:=
 let r:=bitSlice z 65 97 in let y:=bitSlice z 0 32 in
 let d:=HumaWalkChecker.dut_descend r in
 PtwTags.stored_v st false=bitSlice (word st (Stq.id (request (tr (path_at i))))) 12 32 /\
 level st i=negb d /\ page st i=bitSlice (if d then y else r) 10 30 /\
 upper st i=bitSlice (if d then y else r) 20 30.
Theorem from_walk init env s j i:DutTrace.legal init env s (S j) -> (i<3)%nat ->
 let st:=fst(s(S j)) in NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 cached st i=false -> carries st i (NpcDeepStaTlbChannel.record st i).
Proof.
 intros L I st V M K. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 pose proof (NpcDeepStaTlbAlive.agree_walk _ _ _ H U I V M K) as G.
 destruct (NpcDeepStaTlbLive.valid _ _ _ H U I G) as (R&Q&W).
 rewrite (NpcDeepStaTlbChannel.direct _ _ _ H U I V M K).
 destruct (PtwResult.response_spec _ _ _ _ false L R) as [[_ [A _]]|[_ [_ [P [_ Y]]]]].
 { change (word st 271550=1) in A. unfold flag in Q. rewrite A in Q. discriminate Q. }
 set (z:=PtwAligned.packet st false) in *.
 destruct (PtwAligned.aligned _ _ _ _ false L R) as (_&_&B&_).
 change (bitSlice z 64 65=Z.b2z (HumaWalkChecker.dut_descend (bitSlice z 65 97))) in B.
 change (word st 271552=bitSlice (PtwResult.final_pte z) 10 30) in P.
 change (word st 271553=Z.b2z (PtwResult.upper z)) in Y.
 unfold carries,level,page,upper,pte,lo. cbv zeta. rewrite K. cbn [negb].
 split;[exact W|]. unfold flag. rewrite Y,P,page_0,page_10. unfold PtwResult.final_pte,PtwResult.upper.
 rewrite B. destruct (HumaWalkChecker.dut_descend (bitSlice z 65 97));repeat split;reflexivity.
Qed.
End NpcDeepStaTlbPte.
