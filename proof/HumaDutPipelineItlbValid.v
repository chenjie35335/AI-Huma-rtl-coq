From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPtwNextHot HumaDutPtwNextCache HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextWays.
From Huma Require Import HumaDutPtwNextOneHot HumaDutPtwNextLineHistory HumaDutPtwNextRecent HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextWrite HumaDutCapture HumaDutPtwNextCanonical.
From Huma Require Import HumaDutPipelineItlbGate HumaDutPipelineItlbHit.
Module PipelineItlbValid.
Import PipelineItlbGate.
Import Bus.
Definition one:=VExprBinOp VBinShl (RV.cast 64 (RV.lit 1 1)) (VExprBinOp VBinMul (node 262124) (RV.num 1)).
Definition vector st:=word st 262123.
Definition tail st:=word st 262124.
Section Edge.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st 64).
Lemma shifted : G (node 159327) (2^tail st).
Proof.
 pose proof (PhysicalPc.get d st H 262124 6 867 314 ltac:(vm_compute;auto)) as [N V].
 change (0<=tail st<64) in N.
 apply (MatchFtqBus.wiring _ _ H 159327 64 14 181 one _ ltac:(vm_compute;reflexivity) ltac:(lia)).
 split.
 - split;[apply Z.pow_nonneg;lia|apply Z.pow_lt_mono_r;lia].
 - unfold ev,one,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
   change (value 64 (Z.shiftl 1 ((tail st mod 64*1) mod 2^32))=value 64 (2^tail st)).
   rewrite (Z.mod_small _ _ N),Z.mul_1_r,Z.mod_small,Z.shiftl_mul_pow2 by lia. now rewrite Z.mul_1_l.
Qed.
Lemma insert : G (node 232068) (Z.lor (vector st) (2^tail st)).
Proof.
 apply (MatchFtqBus.wiring _ _ H 232068 64 58 60 (VExprBinOp VBinBOr (node 262123) (node 159327)) _ ltac:(vm_compute;reflexivity) ltac:(lia)).
 refine (MatchFtqBus.set_bits _ _ 64 ltac:(lia) _ _ _ _ _ shifted).
 exact (PhysicalPc.get d st H 262123 64 867 313 ltac:(vm_compute;auto)).
Qed.
Definition advance := if flag st 260321 then 0 else
 if flag st 159325 then Z.lor (vector st) (2^tail st) else vector st.
Lemma update (U:routed d st) b: PhysicalGuard.read d st 2 b ->
 word st 330365=if b then advance else 0.
Proof.
 intro R. assert (Z:G (RV.lit 64 0) 0) by (split;[lia|reflexivity]).
 pose proof (tap_bit d st H 260321 865 1262 ltac:(vm_compute;auto)) as F.
 assert (D:G (node 330372) advance).
 { unfold advance. destruct (flag st 260321) eqn:E.
   - exact (LoadLogic.mux _ _ H 330372 406 707 64 260321 (RV.lit 64 0) (node 330370) true 0 (word st 330370)
      ltac:(vm_compute;reflexivity) ltac:(lia) F Z (PhysicalPc.get _ _ H 330370 64 403 411 ltac:(vm_compute;auto))).
   - pose proof (LoadLogic.mux _ _ H 330368 400 35 64 159325 (node 232068) (node 262123) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit d st H 159325 393 174 ltac:(vm_compute;auto))
      insert (PhysicalPc.get _ _ H 262123 64 867 313 ltac:(vm_compute;auto))) as A.
     pose proof (PtwAddress.inactive _ _ H U 330370 403 411 260321 381769 330368 1173 64 _
       ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) F A) as B.
     exact (LoadLogic.mux _ _ H 330372 406 707 64 260321 (RV.lit 64 0) (node 330370) false 0 _
        ltac:(vm_compute;reflexivity) ltac:(lia) F Z B). }
 exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H 330365 413 94 64 2 (node 330372) (RV.lit 64 0) b _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) R D Z)).
Qed.
End Edge.
Lemma previous start env snaps j q:
 DutTrace.legal start env snaps (S j) ->
 let st:=fst(snaps j) in let after:=fst(snaps(S j)) in let en:=flag (env j) reset_n_id in
 present after (PtwCache.idx q)=true ->
 en=true /\ (PtwWrite.write st q=true \/ present st (PtwCache.idx q)=true).
Proof.
  intros L st after en. destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }

  assert (F:Capture.ff 64 (Tap 262123 64 None 867 313) (Tap 330365 64 None 413 94))
    by (vm_compute;repeat constructor;discriminate).
  pose proof (Capture.capture _ _ _ J D _ _ _ F) as A.
  change (word after 262123=word st 330365) in A.
  unfold present. rewrite A,(update d st H U en R).
  destruct en;[|rewrite Z.bits_0;discriminate].
  intro P. split;[reflexivity|]. revert P.
  unfold advance. destruct (flag st 260321);[rewrite Z.bits_0;discriminate|].
  unfold PtwWrite.write,PtwArray.enabled.
  rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 177142 400 33 2 159325 true _
   ltac:(vm_compute;reflexivity) R (tap_bit _ _ H 159325 393 174 ltac:(vm_compute;auto)))).
  fold st. destruct (flag st 159325);[|auto].
  rewrite Z.lor_spec. intros B. apply orb_true_iff in B. destruct B as [B|B];[right;exact B|].
  left. change ((PtwCache.idx q=?tail st)=true). apply Z.eqb_eq.
  destruct (Z.eq_dec (PtwCache.idx q) (tail st));[auto|]. rewrite Z.pow2_bits_false in B by lia. discriminate.
Qed.
Theorem history start env s j q:
 DutTrace.legal start env s j -> (0<j)%nat ->
 present (fst(s j)) (PtwCache.idx q)=true ->
 exists v,PtwRecent.last_write s j q v /\ PtwLineHistory.uninterrupted env j v.
Proof.
 induction j as [|j IH];intros L J A;[lia|].
 destruct (previous _ _ _ _ _ L A) as [R X].
 assert (B:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (m&ins&outs&rows&_&_&_&_&_&[_ Reset]&_).
   unfold flag,word in R. rewrite Reset in R. discriminate. }
 destruct (PtwWrite.write (fst(s j)) q) eqn:W.
 - exists j. split;[split;[lia|split;[exact W|intros m M;lia]]|intros m M;lia].
 - destruct X as [X|X];[congruence|].
   destruct (IH (DutEdge.previous _ _ _ _ L) B X) as [v [[T [Y No]] G]].
   exists v. split.
   + split;[lia|split;[exact Y|]]. intros m M. destruct (Nat.eq_dec m j) as [->|];[exact W|apply No;lia].
   + intros m M. destruct (Nat.eq_dec m j) as [->|];[|apply G;lia].
     destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
     destruct (Q _ _ _ Retire.reset_row) as [w [Z U]].
     change (0<=w<2) in Z. change (sfind 2 (env j)=value 1 w) in U.
     unfold flag,word,reset_n_id in R. rewrite U in R. assert (w=0 \/ w=1) as [-> | ->] by lia;[discriminate|].
     split;[cbn;lia|exact U].
Qed.

End PipelineItlbValid.
