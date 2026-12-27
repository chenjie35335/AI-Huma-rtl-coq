From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuStage.

From Huma Require Import HumaDutPipelineLoadPaWire HumaDutStqStaResult HumaDutStqStaMode.
From Huma Require Import HumaDutPack HumaDutExLoadMux HumaNative HumaDutGuard HumaDutNpcDeepLdIqLsuTlPins HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuDataPins HumaDutPipelineLoadPaMode HumaDutNpcDeepStaTlbMux HumaDutNpcDeepLoadTlbLane HumaDutStore HumaDutSelect HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuFault.
Module PipelineLoadBarePins.
Import HumaNative Select NativeStore NpcDeepLdIqLsuStage PipelineLoadPaMode.
Definition muxes i:=
 match i with
 |14%nat=>(L 288326 788 12,L 288479 788 11,L 288478 787 914,L 95944 788 68)
 |15%nat=>(L 287035 788 49,L 287188 788 48,L 287187 787 948,L 95963 788 235)
 |16%nat=>(L 286477 788 55,L 286630 788 54,L 286629 788 2,L 95982 788 368)
 |_ =>(L 285859 794 721,L 286010 794 720,L 286009 794 703,L 96001 794 739)
 end.
Lemma layout i:(14<=i<18)%nat ->
 let ' (((h,l),y),k):=muxes i in
 drives h 1 (VExprCond (op (u (row i))) (RV.lit 1 0) (op y)) /\
 atwidth y 1 /\ atwidth l 1 /\
 drives k 1 (VExprBinOp VBinEq (join 2 1 (op h) (op l)) (RV.lit 2 2)) /\
 two (resp (line1 i)) (c (row i)) k.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute; repeat constructor; discriminate.
Qed.
Lemma clean d st i:observed d st -> StqStaMode.direct st=true -> (14<=i<18)%nat ->
 flag st (id(fault(line1 i)))=false.
Proof.
 intros H B I. destruct (verified _ I) as (_&_&_&_&_&_&_&_&R&_&N&F&_).
 rewrite (conjunction _ _ H _ _ _ F (width_of _ _ _ N) R).
 pose proof (layout i I) as X. destruct (muxes i) as [[[h l] y] k]. destruct X as (D&Y&Z&E&W).
 destruct (pins i I) as (_&_&C&U&_&_&T&_&A&G&J&_).
 rewrite (conjunction _ _ H _ _ _ W T (width_of _ _ _ E)),(conjunction _ _ H _ _ _ C A G).
 assert (K:flag st (id PipelineLoadPaMode.direct)=StqStaMode.direct st).
 { rewrite <-(StqStaMode.effective_dut d st H). exact (StqStaResult.bare_eq d st H). }
 pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ J)) as P.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as L1. pose proof (tap_bit _ _ H _ _ _ Z) as L2.
 assert (V:PhysicalGuard.read d st (id k) (flag st (id h) && negb (flag st (id l)))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ E).
   unfold ev,op,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read,rd in L1,L2. rewrite L1,L2.
   destruct (flag st (id h)),(flag st (id l));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ V).
 rewrite K,B in P. destruct (flag st (id(f (row i))));[|rewrite andb_false_r;reflexivity].
 assert (Off:flag st (id h)=false).
 { unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D P
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ Y)). reflexivity. }
 rewrite Off,!andb_false_r. reflexivity.
Qed.
Import NpcDeepLdIqLsuTlPins NpcDeepLdIqLsuTlMux.
Lemma incoming d st q:observed d st -> StqStaMode.direct st=true -> 0<=q<64 ->
 (NpcDeepLdIqLsuFault.incoming st q=?1)=false.
Proof.
 intros H D Q.
 assert (P:forall i,(14<=i<18)%nat -> (field33 st q i =?1)=false).
 { induction i as [|i IH];intro I;[lia|].
   rewrite (NpcDeepLdIqLsuTlMux.mux d st q H Q (S i) I). destruct (target _ _ _);[exact (clean _ _ _ H D I)|].
   destruct (Nat.eqb_spec (S i) 14);[reflexivity|].
   replace (S i-1)%nat with i by lia. apply IH;lia. }
 pose proof (P 17%nat ltac:(lia)) as Z. unfold field33 in Z. rewrite (proj1 (wires _ 17%nat Q ltac:(lia))) in Z. exact Z.
Qed.
End PipelineLoadBarePins.
