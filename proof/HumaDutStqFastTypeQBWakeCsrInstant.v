From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqDataTag HumaDutCsrPathRowLaunch
 HumaDutCsrPathRowIssue HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldClear
 HumaDutCsrPathRowRead.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrPick HumaDutStqFastTypeQBWakeCsrFirst
 HumaDutStqFastTypeQBWakeCsrOrder HumaDutStqFastTypeQBWakeCsrDepart.
Module StqFastTypeQBWakeCsrInstant.
Import CsrPathRowLaunch CsrPathRowIssue StqDataTag CsrNormalSlotMux CsrNormalSlotHistory
 StqFastTypeQBWakeCsrOrder StqFastTypeQBWakeCsrDepart.
Lemma wake init env s t p :
 DutTrace.legal init env s (S p) -> load (fst(s(S p)))=true ->
 entry s t (S p) O O -> (S t<p)%nat ->
 (flag (fst(s p)) 52741=true \/ flag (fst(s p)) 52756=true) ->
 transition (fst(s p)).
Proof.
 intros L Load Ent Q M.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f J].
 assert (E:flag (fst(s p)) 52775=true).
 { destruct M as [M|M].
   - exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ J (ReadZero.L 52741 509 439) (ReadZero.L 52775 507 242)
       (ReadZero.L 52740 402 350) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M)).
   - exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ J (ReadZero.L 52756 509 440) (ReadZero.L 52775 507 242)
       (ReadZero.L 52755 402 351) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M)). }
 destruct (CsrPathRowLaunch.selected _ _ O J ltac:(lia) E) as [h [B K]].
 destruct (picked _ _ _ J B K) as [R F].
 pose proof Ent as [[T [I U]] [_ Y]].
 pose proof (CsrPathRowRead.current _ _ O O H ltac:(lia) I Y) as V.
 assert (A:ready (fst(s p)) O=false).
 { destruct h;[|apply F;lia].
   pose proof (StqFastTypeQBHeldOneIssue.retained _ _ _ p _ O L ltac:(lia) I V (fun r B0=>U r ltac:(lia))) as X.
   rewrite (StqFastTypeQBHeldClear.clear_set _ _ O _ J ltac:(lia) I E K) in X. discriminate. }
 exact (reason _ _ _ _ L (proj1 (proj1 (CsrPathRowHistory.previous _ _ _ _ O L I V))) (U p ltac:(lia))
   (StqFastTypeQBWakeCsrPick.blocked _ _ _ _ _ p L Ent Load ltac:(lia) A) (issued _ _ H Y)).
Qed.
Definition safe s p := forall t r, p=S r -> entry s t p O O -> (S t<r)%nat ->
 transition (fst(s r)) -> flag (fst(s r)) 52741=false /\
 ((S(S t)<=Nat.pred r)%nat -> flag (fst(s r)) 52756=true -> flag (fst(s(Nat.pred r))) 52741=false).
Lemma reduce init env s p :
 DutTrace.legal init env s p -> load (fst(s p))=true -> safe s p -> StqFastTypeQBWakeCsrFirst.safe s p.
Proof.
 intros L Load S0 t X T q Q [D|[D E]] _;subst p.
 - destruct (flag (fst(s q)) 52741) eqn:M;[|reflexivity].
   rewrite (proj1 (S0 t q eq_refl X ltac:(lia) (wake _ _ _ _ _ L Load X ltac:(lia) (or_introl M)))) in M. discriminate.
 - exact (proj2 (S0 t (S q) eq_refl X ltac:(lia) (wake _ _ _ _ _ L Load X ltac:(lia) (or_intror E))) ltac:(cbn;lia) E).
Qed.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 safe s (last_load s j) ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L N B G X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (CsrNormalSlotHistory.past _ _ _ _ L ltac:(lia) V) as [T [Load _]].
 exact (StqFastTypeQBWakeCsrFirst.priority _ _ _ _ _ L N B G
    (reduce _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) Load X)).
Qed.
End StqFastTypeQBWakeCsrInstant.
