// B8 — see ../SPEC.md
class C; rand bit [7:0] op, rd, rs, rt; rand bit [15:0] imm;
  constraint c_op { op dist { [0:9] :/ 50, [10:11] :/ 20, [12:13] :/ 15, [14:15] :/ 15 }; }
  constraint c_reg { rd inside {[1:8]}; rs inside {[0:8], 28}; rt inside {[0:8]}; }
  constraint c_mem { (op >= 10 && op <= 13) -> (rs == 28 && imm % 4 == 0 && imm < 256);
                     (op < 10 || op > 13) -> rs != 28; }
  constraint c_br  { (op >= 14) -> imm < 8; } endclass
module tb;
function automatic bit ok_b8(C o); bit mem = o.op >= 10 && o.op <= 13;
  return o.op <= 15 && o.rd >= 1 && o.rd <= 8 && (o.rs <= 8 || o.rs == 28) && o.rt <= 8
    && (!mem || (o.rs == 28 && o.imm % 4 == 0 && o.imm < 256)) && (mem || o.rs != 28) && (o.op < 14 || o.imm < 8);
endfunction

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(ok_b8(o))) begin fail++; continue; end
      ok++; acc += real'((o.op >= 10 && o.op <= 11));
      if (real'((o.op >= 10 && o.op <= 11)) < 4) hist[int'((o.op >= 10 && o.op <= 11))]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
