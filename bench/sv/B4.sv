// B4 — see ../SPEC.md
class C; rand bit [7:0] d [8];
  constraint c { foreach (d[i]) { d[i] < 100; if (i > 0) d[i] >= d[i-1]; }
                 d.sum() with (int'(item)) < 400; } endclass
module tb;
function automatic bit ok_b4(C o); int s = 0;
  for (int i = 0; i < 8; i++) begin if (o.d[i] >= 100) return 0; if (i > 0 && o.d[i] < o.d[i-1]) return 0; s += o.d[i]; end
  return s < 400; endfunction

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(ok_b4(o))) begin fail++; continue; end
      ok++; acc += real'(o.d[0]);
      if (real'(o.d[0]) < 4) hist[int'(o.d[0])]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
