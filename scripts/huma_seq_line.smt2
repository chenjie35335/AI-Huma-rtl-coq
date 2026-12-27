; RV32 word lanes, RTL frontend/icache/icache_resp.sv and sequential_next_pc.sv.
; pc is the fetch group base. x is the last lane of the valid prefix.
; This is a local BV model. It does not assert reachability from reset.
(set-logic QF_BV)
(declare-const pc (_ BitVec 32))
(declare-const single Bool)
(define-fun low ((p (_ BitVec 32))) (_ BitVec 32) (bvand p #x0000003f))
(define-fun line ((p (_ BitVec 32))) (_ BitVec 32) (bvand p #xffffffc0))
(define-fun base () (_ BitVec 32) (bvlshr (low pc) #x00000002))
(define-fun left () (_ BitVec 32) (bvsub #x00000010 base))
(define-fun len () (_ BitVec 32)
 (ite single #x00000001 (ite (bvult left #x00000008) left #x00000008)))
(define-fun x () (_ BitVec 32) (bvsub len #x00000001))
(define-fun cur () (_ BitVec 32) (bvadd pc (bvshl x #x00000002)))
(define-fun endpc () (_ BitVec 32) (bvadd pc (bvshl len #x00000002)))
(define-fun seq () (_ BitVec 32) (ite (= (line pc) (line endpc)) endpc (line endpc)))
(push)
; No exceptions to this characterization, including 32-bit overflow.
(assert (distinct (distinct seq (bvadd cur #x00000004)) (bvugt (low cur) #x0000003c)))
(check-sat)
(pop)
; A halfword-aligned address is insufficient in the local model.
(assert (= (bvand cur #x00000001) #x00000000))
(assert (distinct seq (bvadd cur #x00000004)))
(check-sat)
(get-value (pc single x cur endpc seq))
